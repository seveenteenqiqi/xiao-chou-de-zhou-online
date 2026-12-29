// 小丑德州联机桌 — 零依赖 Node 服务（内置 http + SSE 推送 + POST 操作）
// 服务端权威：发牌、行动顺序、边池、结算全在服务端；底牌只发给本人。
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const BUYIN = 10000;
const ACTION_SECONDS = 45;
const BLIND_SCHEDULE = [10, 15, 20, 30, 40, 60, 80, 100, 150, 200, 300, 400, 600, 800, 1000, 1500, 2000, 3000, 5000];
const blindForHand = (handNo) => {
  const level = Math.floor((Math.max(1, handNo) - 1) / 10);
  const sb = BLIND_SCHEDULE[Math.min(level, BLIND_SCHEDULE.length - 1)] * (level >= BLIND_SCHEDULE.length ? Math.pow(2, level - BLIND_SCHEDULE.length + 1) : 1);
  return { sb, bb: sb * 2, level: level + 1 };
};

const BOTS = [
  { name: '笑面杰克', style: 'station' },   // 跟注站
  { name: '红唇玛丽', style: 'tag' },       // 紧凶
  { name: '独眼汤姆', style: 'rock' },      // 岩石埋伏
  { name: '疯帽比尔', style: 'maniac' },    // 疯子
  { name: '算牌萨姆', style: 'shark' },     // 冷血鲨鱼
];

// ---------- 牌型评估 ----------
const RANKS = '23456789TJQKA';
const rankOf = (c) => RANKS.indexOf(c[0]) + 2;
const suitOf = (c) => c[1];
function eval5(cards) {
  const ranks = cards.map(rankOf).sort((a, b) => b - a);
  const flush = cards.every((c) => suitOf(c) === suitOf(cards[0]));
  const uniq = [...new Set(ranks)];
  let straightHigh = 0;
  if (uniq.length === 5) {
    if (uniq[0] - uniq[4] === 4) straightHigh = uniq[0];
    else if (uniq.join(',') === '14,5,4,3,2') straightHigh = 5;
  }
  const counts = {};
  ranks.forEach((r) => (counts[r] = (counts[r] || 0) + 1));
  const groups = Object.entries(counts).map(([r, n]) => ({ r: +r, n })).sort((a, b) => b.n - a.n || b.r - a.r);
  const tie = groups.map((g) => g.r);
  if (straightHigh && flush) return [8, straightHigh];
  if (groups[0].n === 4) return [7, ...tie];
  if (groups[0].n === 3 && groups[1].n === 2) return [6, ...tie];
  if (flush) return [5, ...ranks];
  if (straightHigh) return [4, straightHigh];
  if (groups[0].n === 3) return [3, ...tie];
  if (groups[0].n === 2 && groups[1].n === 2) return [2, ...tie];
  if (groups[0].n === 2) return [1, ...tie];
  return [0, ...ranks];
}
function cmpScore(a, b) {
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    const d = (a[i] || 0) - (b[i] || 0);
    if (d) return d;
  }
  return 0;
}
function evaluate7(cards) {
  let best = null;
  for (let i = 0; i < cards.length; i++)
    for (let j = i + 1; j < cards.length; j++) {
      const five = cards.filter((_, k) => k !== i && k !== j);
      if (five.length !== 5) continue;
      const s = eval5(five);
      if (!best || cmpScore(s, best) > 0) best = s;
    }
  return best || eval5(cards.slice(0, 5));
}
const HAND_NAMES = ['高牌', '一对', '两对', '三条', '顺子', '同花', '葫芦', '四条', '同花顺'];

// 边池分层：contribs = [{seat, amount, folded}]，返回 [{amount, eligible:[seat], contributors:[seat]}]
function computePots(contribs) {
  const layers = [];
  let prev = 0;
  const levels = [...new Set(contribs.map((c) => c.amount).filter((a) => a > 0))].sort((a, b) => a - b);
  for (const lv of levels) {
    const inLayer = contribs.filter((c) => c.amount >= lv);
    layers.push({
      amount: (lv - prev) * inLayer.length,
      eligible: inLayer.filter((c) => !c.folded).map((c) => c.seat),
      contributors: inLayer.map((c) => c.seat),
    });
    prev = lv;
  }
  return layers;
}

// ---------- 牌桌状态 ----------
function emptySeat(i) {
  return {
    idx: i, kind: 'empty', name: '', clientId: null, botStyle: null,
    stack: 0, hole: [], folded: true, inHand: false, betRound: 0, betHand: 0,
    acted: false, lastAction: '', bubble: '', bubbleUntil: 0, reveal: false, connected: false,
  };
}
const G = {
  seats: Array.from({ length: 6 }, (_, i) => emptySeat(i)),
  queue: [],            // [{clientId, name}]
  clients: new Map(),   // clientId -> {token, name}
  hostId: null,
  botsEnabled: true,
  phase: 'waiting',     // waiting | playing | showdown
  handNo: 0,
  dealer: -1,
  board: [],
  deck: [],
  street: '',           // preflop|flop|turn|river
  currentBet: 0,
  minRaiseSize: 0,
  actor: -1,
  actorDeadline: 0,
  lastAggressor: -1,
  settlement: [],
  log: [],
  status: '等朋友入座，桌主点「开始牌局」开打',
};
let actorTimer = null, botTimer = null, nextHandTimer = null;

function log(msg) {
  G.log.unshift(msg);
  G.log = G.log.slice(0, 30);
}
function fillBots() {
  if (!G.botsEnabled) return;
  const used = new Set(G.seats.filter((s) => s.kind === 'bot').map((s) => s.name));
  for (const seat of G.seats) {
    if (seat.kind !== 'empty') continue;
    const bot = BOTS.find((b) => !used.has(b.name));
    if (!bot) break;
    used.add(bot.name);
    Object.assign(seat, { kind: 'bot', name: bot.name, botStyle: bot.style, stack: BUYIN, clientId: null });
  }
}
fillBots();

const activeSeats = () => G.seats.filter((s) => s.kind !== 'empty' && s.stack > 0);
const inHandSeats = () => G.seats.filter((s) => s.inHand && !s.folded);
function nextIdx(from, pred) {
  for (let k = 1; k <= 6; k++) {
    const i = (from + k) % 6;
    if (pred(G.seats[i])) return i;
  }
  return -1;
}
const potTotal = () => G.seats.reduce((a, s) => a + s.betHand, 0);

// ---------- 视图（底牌遮罩） ----------
function viewFor(clientId) {
  const mySeat = G.seats.findIndex((s) => s.clientId && s.clientId === clientId);
  const blinds = blindForHand(Math.max(1, G.handNo));
  let legal = null;
  if (G.phase === 'playing' && G.actor === mySeat && mySeat >= 0) {
    const s = G.seats[mySeat];
    const toCall = Math.min(G.currentBet - s.betRound, s.stack);
    legal = {
      toCall,
      canCheck: G.currentBet === s.betRound,
      minRaiseTo: Math.min(G.currentBet + G.minRaiseSize, s.betRound + s.stack),
      maxRaiseTo: s.betRound + s.stack,
      pot: potTotal(),
    };
  }
  return {
    phase: G.phase, handNo: G.handNo, dealer: G.dealer, board: G.board,
    street: G.street, pot: potTotal(), currentBet: G.currentBet,
    actor: G.actor, actorDeadline: G.actorDeadline,
    blinds, botsEnabled: G.botsEnabled, status: G.status,
    settlement: G.settlement, log: G.log,
    queue: G.queue.map((q) => q.name),
    you: { seat: mySeat, isHost: clientId === G.hostId, queued: G.queue.some((q) => q.clientId === clientId) },
    legal,
    seats: G.seats.map((s) => ({
      idx: s.idx, kind: s.kind, name: s.name, stack: s.stack,
      folded: s.folded, inHand: s.inHand, betRound: s.betRound, betHand: s.betHand,
      lastAction: s.lastAction, connected: s.connected,
      bubble: Date.now() < s.bubbleUntil ? s.bubble : '',
      isHost: s.clientId && s.clientId === G.hostId,
      hole: s.hole.length
        ? (s.idx === mySeat || s.reveal || (G.phase === 'showdown' && s.inHand && !s.folded) ? s.hole : [null, null])
        : [],
    })),
  };
}

// ---------- SSE ----------
const sseClients = new Map(); // clientId -> Set<res>
function broadcast() {
  for (const [cid, set] of sseClients) {
    const data = `data: ${JSON.stringify(viewFor(cid))}\n\n`;
    for (const res of set) { try { res.write(data); } catch (_) {} }
  }
}
setInterval(() => {
  for (const set of sseClients.values()) for (const res of set) { try { res.write(': ping\n\n'); } catch (_) {} }
}, 25000).unref();

// ---------- 入座 / 离座 ----------
function seatHuman(clientId, name) {
  // 优先空位，其次顶掉机器人
  let seat = G.seats.find((s) => s.kind === 'empty') || G.seats.find((s) => s.kind === 'bot');
  if (!seat) return false;
  Object.assign(seat, {
    kind: 'human', name, clientId, botStyle: null, stack: BUYIN,
    hole: [], folded: true, inHand: false, betRound: 0, betHand: 0, lastAction: '', reveal: false,
  });
  if (!G.hostId) G.hostId = clientId;
  log(`${name} 入座 ${seat.idx + 1} 号位`);
  return true;
}
function join(clientId, name) {
  const existing = G.seats.find((s) => s.clientId === clientId);
  if (existing) { existing.connected = true; return; }
  if (G.queue.some((q) => q.clientId === clientId)) return;
  if (G.phase === 'playing') {
    G.queue.push({ clientId, name });
    log(`${name} 进来了，排队等下一局入座`);
  } else if (!seatHuman(clientId, name)) {
    G.queue.push({ clientId, name });
  }
}
function removeHuman(clientId, reason) {
  const seat = G.seats.find((s) => s.clientId === clientId);
  G.queue = G.queue.filter((q) => q.clientId !== clientId);
  if (seat) {
    log(`${seat.name} ${reason}`);
    const wasActor = G.phase === 'playing' && G.actor === seat.idx;
    const keep = { idx: seat.idx };
    Object.assign(seat, emptySeat(seat.idx), keep);
    seat.folded = true;
    if (G.phase !== 'playing') fillBots();
    if (wasActor) afterAction();
  }
  if (G.hostId === clientId) {
    const next = G.seats.find((s) => s.kind === 'human');
    G.hostId = next ? next.clientId : null;
  }
}

// ---------- 开局 ----------
function startHand() {
  if (G.phase === 'playing') return { error: '牌局进行中' };
  clearTimeout(nextHandTimer);
  // 排队的人入座顶机器人
  while (G.queue.length) {
    const q = G.queue[0];
    if (!seatHuman(q.clientId, q.name)) break;
    G.queue.shift();
  }
  fillBots();
  // 机器人输光自动重新买入，保持牌桌
  for (const s of G.seats) if (s.kind === 'bot' && s.stack <= 0) s.stack = BUYIN;
  const act = activeSeats();
  if (act.length < 2) return { error: '至少 2 个人才能开局' };
  if (!act.some((s) => s.kind === 'human')) return { error: '没有真人在桌上' };

  G.handNo += 1;
  const { sb, bb, level } = blindForHand(G.handNo);
  G.deck = [];
  for (const r of RANKS) for (const su of 'shdc') G.deck.push(r + su);
  for (let i = G.deck.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [G.deck[i], G.deck[j]] = [G.deck[j], G.deck[i]];
  }
  G.board = [];
  G.settlement = [];
  G.street = 'preflop';
  G.lastAggressor = -1;
  for (const s of G.seats) {
    s.hole = []; s.betRound = 0; s.betHand = 0; s.acted = false;
    s.lastAction = ''; s.reveal = false;
    s.inHand = s.kind !== 'empty' && s.stack > 0;
    s.folded = !s.inHand;
  }
  // 庄家轮转到下一个有筹码的座位
  G.dealer = nextIdx(G.dealer, (s) => s.inHand);
  const players = G.seats.filter((s) => s.inHand);
  let sbIdx, bbIdx, firstActor;
  if (players.length === 2) {
    sbIdx = G.dealer; // 单挑：庄家是小盲
    bbIdx = nextIdx(G.dealer, (s) => s.inHand);
    firstActor = G.dealer;
  } else {
    sbIdx = nextIdx(G.dealer, (s) => s.inHand);
    bbIdx = nextIdx(sbIdx, (s) => s.inHand);
    firstActor = nextIdx(bbIdx, (s) => s.inHand); // UTG
  }
  for (const s of players) s.hole = [G.deck.pop(), G.deck.pop()];
  postBlind(sbIdx, sb, '小盲');
  postBlind(bbIdx, bb, '大盲');
  G.currentBet = Math.max(...players.map((s) => s.betRound));
  G.minRaiseSize = bb;
  G.phase = 'playing';
  G.status = `第 ${G.handNo} 局 · 盲注 ${sb}/${bb}（第 ${level} 级）`;
  log(G.status);
  setActor(firstActor);
  broadcast();
  return { ok: true };
}
function postBlind(idx, amount, label) {
  const s = G.seats[idx];
  const pay = Math.min(amount, s.stack);
  s.stack -= pay; s.betRound += pay; s.betHand += pay;
  s.lastAction = `${label} ${pay}`;
}

function setActor(idx) {
  clearTimeout(actorTimer); clearTimeout(botTimer);
  // 跳过已弃牌/全下的人
  let guard = 0;
  while (idx >= 0 && guard++ < 12) {
    const s = G.seats[idx];
    if (s.inHand && !s.folded && s.stack > 0) break;
    idx = nextIdx(idx, (x) => x.inHand && !x.folded && x.stack > 0);
  }
  G.actor = idx;
  if (idx < 0) { advanceStreet(); return; }
  const seat = G.seats[idx];
  G.actorDeadline = Date.now() + ACTION_SECONDS * 1000;
  if (seat.kind === 'bot') {
    botTimer = setTimeout(() => botAct(idx), 900 + Math.random() * 1100);
  } else {
    actorTimer = setTimeout(() => {
      if (G.phase === 'playing' && G.actor === idx) {
        applyAction(idx, G.currentBet === seat.betRound ? 'check' : 'fold');
      }
    }, ACTION_SECONDS * 1000);
  }
  broadcast();
}

// ---------- 行动 ----------
function applyAction(idx, action, raiseTo) {
  if (G.phase !== 'playing' || G.actor !== idx) return { error: '还没轮到你' };
  const s = G.seats[idx];
  const toCall = G.currentBet - s.betRound;
  if (action === 'fold') {
    if (toCall === 0) action = 'check';
    else { s.folded = true; s.lastAction = '弃牌'; }
  }
  if (action === 'check') {
    if (toCall > 0) return { error: '不能让牌，要跟注或弃牌' };
    s.lastAction = '让牌';
  } else if (action === 'call') {
    const pay = Math.min(toCall, s.stack);
    s.stack -= pay; s.betRound += pay; s.betHand += pay;
    s.lastAction = s.stack === 0 ? `全下跟注 ${s.betRound}` : `跟注 ${s.betRound}`;
  } else if (action === 'raise' || action === 'allin') {
    let target = action === 'allin' ? s.betRound + s.stack : Math.floor(raiseTo || 0);
    const maxTo = s.betRound + s.stack;
    const minTo = Math.min(G.currentBet + G.minRaiseSize, maxTo);
    if (target < minTo) target = minTo;
    if (target > maxTo) target = maxTo;
    if (target <= G.currentBet) { // 筹码不够加注，退化为全下跟注
      const pay = s.stack;
      s.stack = 0; s.betRound += pay; s.betHand += pay;
      s.lastAction = `全下 ${s.betRound}`;
    } else {
      const raiseSize = target - G.currentBet;
      const pay = target - s.betRound;
      s.stack -= pay; s.betRound = target; s.betHand += pay;
      if (raiseSize >= G.minRaiseSize) G.minRaiseSize = raiseSize;
      G.currentBet = target;
      G.lastAggressor = idx;
      for (const o of G.seats) if (o.idx !== idx && o.inHand && !o.folded && o.stack > 0) o.acted = false;
      s.lastAction = s.stack === 0 ? `全下 ${target}` : (toCall > 0 ? `加注到 ${target}` : `下注 ${target}`);
    }
  }
  s.acted = true;
  log(`${s.name} ${s.lastAction}`);
  afterAction();
  return { ok: true };
}

function afterAction() {
  const alive = inHandSeats();
  if (alive.length <= 1) { settleFoldWin(alive[0]); return; }
  const canAct = alive.filter((s) => s.stack > 0);
  const roundDone = canAct.every((s) => s.acted && s.betRound === G.currentBet);
  if (roundDone) { advanceStreet(); return; }
  const next = nextIdx(G.actor, (s) => s.inHand && !s.folded && s.stack > 0 && (!s.acted || s.betRound < G.currentBet));
  if (next < 0) { advanceStreet(); return; }
  setActor(next);
}

function advanceStreet() {
  clearTimeout(actorTimer); clearTimeout(botTimer);
  const alive = inHandSeats();
  if (alive.length <= 1) { settleFoldWin(alive[0]); return; }
  for (const s of G.seats) { s.betRound = 0; s.acted = false; if (s.inHand && !s.folded) s.lastAction = s.stack === 0 ? '全下' : ''; }
  G.currentBet = 0;
  G.minRaiseSize = blindForHand(G.handNo).bb;
  G.lastAggressor = -1;
  if (G.street === 'preflop') { G.street = 'flop'; G.board.push(G.deck.pop(), G.deck.pop(), G.deck.pop()); }
  else if (G.street === 'flop') { G.street = 'turn'; G.board.push(G.deck.pop()); }
  else if (G.street === 'turn') { G.street = 'river'; G.board.push(G.deck.pop()); }
  else { settleShowdown(); return; }
  log(`${{ flop: '翻牌', turn: '转牌', river: '河牌' }[G.street]}：${G.board.join(' ')}`);
  const canAct = alive.filter((s) => s.stack > 0);
  if (canAct.length <= 1) {
    // 没人能再行动（都全下），直接发完公共牌摊牌
    while (G.board.length < 5) G.board.push(G.deck.pop());
    settleShowdown();
    return;
  }
  // 翻后从庄家左手边第一个未弃牌者开始（小盲位优先）
  const first = nextIdx(G.dealer, (s) => s.inHand && !s.folded && s.stack > 0);
  setActor(first);
}

// ---------- 结算 ----------
function payPots(showdown) {
  const contribs = G.seats.filter((s) => s.betHand > 0)
    .map((s) => ({ seat: s.idx, amount: s.betHand, folded: s.folded || !s.inHand }));
  const layers = computePots(contribs);
  const lines = [];
  const payouts = {};
  layers.forEach((layer, li) => {
    const label = layers.length === 1 ? '底池' : (li === 0 ? '主池' : `边池${li}`);
    if (layer.contributors.length === 1) {
      const seat = G.seats[layer.contributors[0]];
      payouts[seat.idx] = (payouts[seat.idx] || 0) + layer.amount;
      lines.push(`未跟注 ${layer.amount} 退回 ${seat.name}（不算赢）`);
      return;
    }
    let winners = layer.eligible;
    let handName = '';
    if (showdown && winners.length > 1) {
      const scored = winners.map((i) => ({ i, score: evaluate7([...G.seats[i].hole, ...G.board]) }));
      const best = scored.reduce((a, b) => (cmpScore(b.score, a.score) > 0 ? b : a));
      winners = scored.filter((x) => cmpScore(x.score, best.score) === 0).map((x) => x.i);
      handName = HAND_NAMES[best.score[0]];
    } else if (showdown && winners.length === 1) {
      handName = HAND_NAMES[evaluate7([...G.seats[winners[0]].hole, ...G.board])[0]];
    }
    // 平分，奇数筹码给庄家左手边第一个赢家
    const ordered = winners.slice().sort((a, b) => ((a - G.dealer + 6) % 6) - ((b - G.dealer + 6) % 6));
    const share = Math.floor(layer.amount / winners.length);
    let remainder = layer.amount - share * winners.length;
    for (const w of ordered) {
      const extra = remainder > 0 ? 1 : 0;
      if (remainder > 0) remainder--;
      payouts[w] = (payouts[w] || 0) + share + extra;
    }
    const names = winners.map((w) => G.seats[w].name).join('、');
    lines.push(winners.length > 1
      ? `${label} ${layer.amount}：${names} 平分${handName ? `（${handName}）` : ''}`
      : `${label} ${layer.amount}：${names} 赢下${handName ? `（${handName}）` : ''}`);
  });
  for (const [idx, amt] of Object.entries(payouts)) G.seats[idx].stack += amt;
  return lines;
}

function isWeakHand(seat) {
  if (G.board.length < 3) {
    const [a, b] = seat.hole.map(rankOf);
    return a !== b && Math.max(a, b) < 13; // 无对子且无 A/K 视为弱牌
  }
  const score = evaluate7([...seat.hole, ...G.board]);
  if (score[0] === 0) return true;
  if (score[0] === 1) return !seat.hole.map(rankOf).includes(score[1]); // 对子是公共牌的
  return false;
}

function endHand(lines) {
  G.phase = 'showdown';
  G.actor = -1;
  G.settlement = lines;
  G.status = lines[0] || '本局结束';
  for (const l of lines) log(l);
  broadcast();
  // 有真人在桌就自动开下一局
  if (G.seats.some((s) => s.kind === 'human')) {
    nextHandTimer = setTimeout(() => { if (G.phase === 'showdown') startHand(); }, 8000);
  }
}
function settleFoldWin(winner) {
  clearTimeout(actorTimer); clearTimeout(botTimer);
  if (!winner) { endHand(['本局无人获胜']); return; }
  const lines = payPots(false);
  // 偷鸡奖励：弱牌下注逼全弃、不摊牌
  const { bb } = blindForHand(G.handNo);
  const is27 = winner.hole.map(rankOf).sort((a, b) => a - b).join(',') === '2,7';
  if (G.lastAggressor === winner.idx && isWeakHand(winner)) {
    const reward = (is27 ? 50 : 25) * bb;
    winner.stack += reward;
    winner.reveal = true;
    lines.push(`🃏 ${winner.name} ${is27 ? '27' : ''}偷鸡成功！亮牌 ${winner.hole.join(' ')}，奖励 ${reward}（${is27 ? 50 : 25} 大盲，底池外）`);
  }
  endHand(lines);
}
function settleShowdown() {
  clearTimeout(actorTimer); clearTimeout(botTimer);
  G.street = 'river';
  endHand(payPots(true));
}

// ---------- 机器人 ----------
function botStrength(seat) {
  const [a, b] = seat.hole.map(rankOf);
  if (G.board.length < 3) {
    if (a === b) return 0.55 + a * 0.03;
    let s = (Math.max(a, b) - 2) / 12 * 0.45 + (Math.min(a, b) - 2) / 12 * 0.15;
    if (suitOf(seat.hole[0]) === suitOf(seat.hole[1])) s += 0.05;
    if (Math.abs(a - b) === 1) s += 0.04;
    return s;
  }
  const score = evaluate7([...seat.hole, ...G.board]);
  return Math.min(0.97, 0.18 + score[0] * 0.13 + (score[1] || 0) * 0.004);
}
function botAct(idx) {
  if (G.phase !== 'playing' || G.actor !== idx) return;
  const s = G.seats[idx];
  const toCall = G.currentBet - s.betRound;
  const pot = potTotal();
  const str = botStrength(s) + (Math.random() - 0.5) * 0.08;
  const P = {
    station: { call: 0.12, raise: 0.92, bluff: 0.0, size: 0.5 },   // 笑面杰克：跟注站
    tag:     { call: 0.42, raise: 0.62, bluff: 0.05, size: 0.75 }, // 红唇玛丽：紧凶
    rock:    { call: 0.68, raise: 0.85, bluff: 0.0, size: 1.0 },   // 独眼汤姆：岩石
    maniac:  { call: 0.18, raise: 0.35, bluff: 0.3, size: 1.2 },   // 疯帽比尔：疯子
    shark:   { call: 0.38, raise: 0.66, bluff: 0.12, size: 0.8 },  // 算牌萨姆：鲨鱼
  }[s.botStyle] || { call: 0.4, raise: 0.65, bluff: 0.05, size: 0.75 };
  // 鲨鱼按底池赔率调整跟注门槛
  let callBar = P.call;
  if (s.botStyle === 'shark' && toCall > 0) callBar = Math.max(0.15, toCall / (pot + toCall) + 0.12);
  const bluffing = Math.random() < P.bluff && str < P.call;
  if (str >= P.raise || bluffing) {
    const target = Math.round((G.currentBet + Math.max(G.minRaiseSize, pot * P.size)) / 10) * 10;
    applyAction(idx, 'raise', Math.max(target, G.currentBet + G.minRaiseSize));
  } else if (toCall === 0) {
    applyAction(idx, 'check');
  } else if (str >= callBar || toCall <= blindForHand(G.handNo).bb && str >= callBar - 0.18) {
    applyAction(idx, 'call');
  } else {
    applyAction(idx, 'fold');
  }
}

// ---------- HTTP ----------
const INDEX = fs.readFileSync(path.join(__dirname, 'public', 'index.html'));
function sendJson(res, code, obj) {
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify(obj));
}
function authClient(req, body) {
  const cid = (body && body.clientId) || new URL(req.url, 'http://x').searchParams.get('clientId');
  const token = (body && body.token) || new URL(req.url, 'http://x').searchParams.get('token');
  const rec = cid && G.clients.get(cid);
  return rec && rec.token === token ? cid : null;
}
const server = http.createServer((req, res) => {
  const url = new URL(req.url, 'http://x');
  if (req.method === 'GET' && (url.pathname === '/' || url.pathname === '/index.html')) {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    res.end(INDEX);
    return;
  }
  if (req.method === 'GET' && url.pathname === '/health') return sendJson(res, 200, { ok: true });
  if (req.method === 'GET' && url.pathname === '/api/events') {
    const cid = authClient(req);
    if (!cid) return sendJson(res, 401, { error: '未登录' });
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-store', Connection: 'keep-alive' });
    if (!sseClients.has(cid)) sseClients.set(cid, new Set());
    sseClients.get(cid).add(res);
    const seat = G.seats.find((s) => s.clientId === cid);
    if (seat) seat.connected = true;
    res.write(`data: ${JSON.stringify(viewFor(cid))}\n\n`);
    req.on('close', () => {
      sseClients.get(cid)?.delete(res);
      if (seat && !sseClients.get(cid)?.size) seat.connected = false;
      broadcast();
    });
    return;
  }
  if (req.method === 'GET' && url.pathname === '/api/state') {
    const cid = authClient(req);
    if (!cid) return sendJson(res, 401, { error: '未登录' });
    return sendJson(res, 200, viewFor(cid));
  }
  if (req.method !== 'POST') return sendJson(res, 404, { error: 'not found' });
  let raw = '';
  req.on('data', (c) => { raw += c; if (raw.length > 1e5) req.destroy(); });
  req.on('end', () => {
    let body = {};
    try { body = JSON.parse(raw || '{}'); } catch (_) {}
    if (url.pathname === '/api/join') {
      let { clientId, token, name } = body;
      name = String(name || '玩家').slice(0, 12) || '玩家';
      if (!clientId || !G.clients.has(clientId) || G.clients.get(clientId).token !== token) {
        clientId = crypto.randomUUID();
        token = crypto.randomBytes(16).toString('hex');
        G.clients.set(clientId, { token, name });
      } else {
        G.clients.get(clientId).name = name;
      }
      join(clientId, name);
      broadcast();
      return sendJson(res, 200, { clientId, token, state: viewFor(clientId) });
    }
    const cid = authClient(req, body);
    if (!cid) return sendJson(res, 401, { error: '未登录' });
    const mySeat = G.seats.findIndex((s) => s.clientId === cid);
    const isHost = cid === G.hostId;
    let result = { ok: true };
    switch (url.pathname) {
      case '/api/action':
        result = mySeat >= 0 ? applyAction(mySeat, body.action, body.raiseTo) : { error: '你不在座位上' };
        break;
      case '/api/start':
        result = startHand();
        break;
      case '/api/chat': {
        const text = String(body.text || '').slice(0, 40);
        if (mySeat >= 0 && text) {
          G.seats[mySeat].bubble = text;
          G.seats[mySeat].bubbleUntil = Date.now() + 4000;
          log(`${G.seats[mySeat].name}：${text}`);
        }
        break;
      }
      case '/api/rebuy':
        if (mySeat >= 0 && G.seats[mySeat].stack <= 0 && G.phase !== 'playing') {
          G.seats[mySeat].stack = BUYIN;
          log(`${G.seats[mySeat].name} 重新买入 ${BUYIN}`);
        } else result = { error: '现在不能买入' };
        break;
      case '/api/host/bots':
        if (!isHost) { result = { error: '只有桌主能操作' }; break; }
        if (G.phase === 'playing') { result = { error: '牌局中不能开关机器人' }; break; }
        G.botsEnabled = !!body.enabled;
        if (!G.botsEnabled) for (const s of G.seats) if (s.kind === 'bot') Object.assign(s, emptySeat(s.idx));
        else fillBots();
        log(`桌主${G.botsEnabled ? '开启' : '关闭'}了机器人补位`);
        break;
      case '/api/host/kick': {
        if (!isHost) { result = { error: '只有桌主能操作' }; break; }
        const target = G.seats[body.seat];
        if (target && target.kind === 'human' && target.clientId !== cid) removeHuman(target.clientId, '被桌主请离座位');
        else result = { error: '不能请这个人' };
        break;
      }
      case '/api/host/newtable': {
        if (!isHost) { result = { error: '只有桌主能操作' }; break; }
        clearTimeout(actorTimer); clearTimeout(botTimer); clearTimeout(nextHandTimer);
        G.phase = 'waiting'; G.handNo = 0; G.dealer = -1; G.board = []; G.settlement = [];
        G.actor = -1; G.currentBet = 0; G.street = '';
        for (const s of G.seats) {
          if (s.kind !== 'empty') s.stack = BUYIN;
          s.hole = []; s.inHand = false; s.folded = true; s.betRound = 0; s.betHand = 0; s.lastAction = ''; s.reveal = false;
        }
        G.status = '新开一桌，每人 10,000，桌主点「开始牌局」';
        log('桌主新开一桌');
        break;
      }
      case '/api/leave':
        removeHuman(cid, '离座了');
        break;
      default:
        return sendJson(res, 404, { error: 'not found' });
    }
    broadcast();
    sendJson(res, result.error ? 400 : 200, { ...result, state: viewFor(cid) });
  });
});

if (require.main === module) {
  server.listen(PORT, () => console.log(`小丑德州联机桌 listening on :${PORT}`));
}
module.exports = { evaluate7, computePots, blindForHand, server };
