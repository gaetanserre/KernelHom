/*
 * Interactive proof of the home page: an equality of kernels whose two string diagrams differ by
 * five moves, all found by one call to `kernel_disch`. Each step shows the lines of the proof, the
 * goal and the string diagrams of its two sides. The moves of a step are played one by one.
 */
(() => {
  "use strict";

  const reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)");

  /* Lean code. */

  const CODE = [
    "variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]",
    "  [MeasurableSpace Z] [MeasurableSpace W]",
    "",
    "example (κ : Kernel X Y) (η : Kernel Y Z) (ξ : Kernel Y W)",
    "    (η' : Kernel Z Z) (ξ' : Kernel W W) [IsMarkovKernel κ]",
    "    [IsDeterministic κ] [IsSFiniteKernel η] [IsSFiniteKernel ξ]",
    "    [IsSFiniteKernel η'] [IsSFiniteKernel ξ'] :",
    "    swap Z W ∘ₖ (η' ∥ₖ ξ') ∘ₖ swap W Z ∘ₖ (ξ ∥ₖ η) ∘ₖ",
    "      swap Y Y ∘ₖ (κ ×ₖ κ) = ((ξ' ∘ₖ ξ) ×ₖ (η' ∘ₖ η)) ∘ₖ κ := by",
    "  kernel_disch",
  ];

  /* Lines that are always shown in full, before the proof. */
  const CONTEXT = 3;

  const escape = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

  /* The kernels η and η′ act on one wire, ξ and ξ′ on the other. */
  const NOT_NAME = "(?![\\p{L}\\w'])";
  const ETA = `(?<![\\p{L}\\w])η'?${NOT_NAME}`;
  const XI = `(?<![\\p{L}\\w])ξ'?${NOT_NAME}`;

  /* The tactic is a token, which lights up while it is played. */
  const CODE_RE = new RegExp(
    ["\\b(variable|example|by)\\b", "\\b(kernel_disch)\\b", `(${ETA})`, `(${XI})`].join("|"),
    "gu",
  );

  function highlightCode(line) {
    return escape(line).replace(CODE_RE, (m, kw, tac, eta, xi) => {
      if (kw) return `<span class="kw">${m}</span>`;
      if (tac) return `<span class="tac tok" data-tok="${m}">${m}</span>`;
      if (eta) return `<span class="t-r">${m}</span>`;
      return `<span class="t-s">${m}</span>`;
    });
  }

  /* The parts of a goal that have a counterpart in the diagrams. */
  const GOAL_REFS = {
    "swap Y Y": "YY", "swap W Z": "WZ", "swap Z W": "ZW",
    κ: "k", η: "eta", "η'": "eta2", ξ: "xi", "ξ'": "xi2",
  };
  const GOAL_RE = new RegExp(`swap Y Y|swap W Z|swap Z W|κ|${ETA}|${XI}`, "gu");

  function highlightGoal(goal) {
    return escape(goal).replace(GOAL_RE, (m) => {
      const cls = m[0] === "η" ? ' class="t-r"' : m[0] === "ξ" ? ' class="t-s"' : "";
      return `<span${cls} data-ref="${GOAL_REFS[m]}">${m}</span>`;
    });
  }

  /* Geometry of the diagrams, in the units of their viewBox. */

  const G = {
    W: 200, H: 480, cx: 100, half: 40,
    yIn: 14, yTrunk: 60, yCopy: 100, open: 34, cr: 28,
    yK: 146, c1: 196, r1: 248, c2: 300, r2: 352, c3: 404, yOut: 446,
    // A crossing above the copy is absorbed by it.
    yAbs: 40,
  };

  /* The two strands that leave the copy, on the left and on the right. */
  const A = -1;
  const B = 1;

  const clamp = (x, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, x));
  const lerp = (a, b, t) => a + (b - a) * t;
  const smooth = (a, b, x) => {
    const t = clamp((x - a) / (b - a));
    return t * t * (3 - 2 * t);
  };
  const ease = (t) => 0.5 - 0.5 * Math.cos(Math.PI * t);

  /*
   * Abscissa of a strand at height `y`. Each crossing turns the phase of the strands by half a
   * turn, so that they exchange their sides. Consecutive crossings turn it in opposite directions:
   * a crossing that meets the next one cancels it.
   */
  function strandX(p, side, y) {
    if (y <= G.yCopy) return G.cx;
    const open = smooth(G.yCopy, G.yCopy + G.open, y);
    let phase = 0;
    for (const c of p.cross) phase += c.dir * smooth(c.y - G.cr, c.y + G.cr, y);
    return G.cx + side * G.half * open * Math.cos(Math.PI * phase);
  }

  /* Boxes: class of their colour, reference in the goal and output type. */
  const BOXES = {
    κ: { cls: "k", ref: "k", type: "Y" },
    η: { cls: "r", ref: "eta", type: "Z" },
    "η′": { cls: "r", ref: "eta2", type: "Z" },
    ξ: { cls: "s", ref: "xi", type: "W" },
    "ξ′": { cls: "s", ref: "xi2", type: "W" },
  };
  /* A box on a strand. When two boxes meet, the one of larger depth passes in front. */
  const box = (label, side, y, depth = 0) => ({ label, side, y, depth });
  const cross = (y, dir, opacity = 1) => ({ y, dir, opacity });

  /*
   * Type of the wire of a strand at height `y`: the output type of the last box above. A box above
   * the copy is on both strands.
   */
  function wireType(p, side, y) {
    let type = "X";
    let top = -Infinity;
    for (const b of p.boxes) {
      if ((b.side === side || b.y < G.yCopy) && b.y < y && b.y > top) {
        type = BOXES[b.label].type;
        top = b.y;
      }
    }
    return type;
  }

  /* A crossing swaps the types of the two wires above it, read from left to right. */
  function crossingTypes(p, cy) {
    const y = cy - G.cr;
    const sides = strandX(p, A, y) <= strandX(p, B, y) ? [A, B] : [B, A];
    return sides.map((side) => wireType(p, side, y)).join("");
  }

  /*
   * Left-hand side. The strand A carries η and η′, the strand B carries ξ and ξ′. Below the first
   * crossing, the strand A is on the right.
   */
  const KAPPAS = [box("κ", A, G.yK), box("κ", B, G.yK)];
  const FIRST = [box("η", A, G.r1), box("ξ", B, G.r1)];
  const SECOND = [box("η′", A, G.r2, 1), box("ξ′", B, G.r2, -1)];
  const P_L = {
    cross: [cross(G.c1, 1), cross(G.c2, -1), cross(G.c3, 1)],
    boxes: [...KAPPAS, ...FIRST, ...SECOND],
  };
  /* Right-hand side: κ, then the copy, then ξ′ ∘ₖ ξ on the left and η′ ∘ₖ η on the right. */
  const P_R = {
    cross: [],
    boxes: [
      box("κ", A, G.yTrunk), box("κ", B, G.yTrunk),
      box("ξ", A, G.r1), box("ξ′", A, G.r2), box("η", B, G.r1), box("η′", B, G.r2),
    ],
  };

  /* The moves of `kernel_disch`, as functions of the time from 0 to 1. */

  /* The last crossing slides up through η′ and ξ′, which exchange their places. */
  const C3_MID = 324;
  const slideLast = (t) => ({
    ...P_L,
    cross: [cross(G.c1, 1), cross(G.c2, -1), cross(lerp(G.c3, C3_MID, ease(t)), 1)],
  });
  /* It meets the middle crossing, and both vanish. */
  const cancel = (t) => {
    if (t >= 1) return { ...P_L, cross: [cross(G.c1, 1)] };
    const o = 1 - smooth(0, 0.6, ease(t));
    return {
      ...P_L,
      cross: [cross(G.c1, 1), cross(G.c2, -1, o), cross(lerp(C3_MID, G.c2, ease(t)), 1, o)],
    };
  };
  /* The first crossing slides up through the two boxes κ, then the copy absorbs it. */
  const P_ONE = cancel(1);
  const slideFirst = (t) => ({ ...P_ONE, cross: [cross(lerp(G.c1, G.yCopy, ease(t)), 1)] });
  const absorb = (t) => ({ ...P_ONE, cross: [cross(lerp(G.yCopy, G.yAbs, ease(t)), 1)] });
  /* The two boxes κ go up through the copy and merge. */
  const P_ABS = absorb(1);
  const merge = (t) => {
    const y = lerp(G.yK, G.yTrunk, ease(t));
    return { ...P_ABS, boxes: [box("κ", A, y), box("κ", B, y), ...FIRST, ...SECOND] };
  };

  /* Steps of the proof. */

  const DISCH = { tokens: ["kernel_disch"], name: "kernel_disch" };
  const NATURAL = "Naturality of the swap";
  const GOAL = [
    {
      label: "Goal",
      text:
        "swap Z W ∘ₖ (η' ∥ₖ ξ') ∘ₖ swap W Z ∘ₖ (ξ ∥ₖ η) ∘ₖ swap Y Y ∘ₖ (κ ×ₖ κ) = " +
        "((ξ' ∘ₖ ξ) ×ₖ (η' ∘ₖ η)) ∘ₖ κ",
    },
  ];
  const PROOF = [9, 9];

  const STEPS = [
    {
      lines: [3, 8],
      title: "The statement",
      goals: GOAL,
      L: P_L,
      R: P_R,
      caption:
        "A deterministic kernel <i>κ</i> is a measurable function. On the left, the input is " +
        "copied and <i>κ</i> is applied to both copies. The two results then go through three " +
        "swaps and two layers of kernels. On the right, <i>κ</i> is applied once, and the result " +
        "is copied. In the diagrams, read from top to bottom, the dot copies its input and a " +
        "crossing swaps two wires.",
    },
    {
      lines: PROOF,
      title: "Two swaps cancel",
      goals: GOAL,
      L: P_L,
      R: P_R,
      moves: [
        { ...DISCH, text: NATURAL, duration: 2800, L: slideLast },
        { ...DISCH, text: "A swap is its own inverse", duration: 1800, L: cancel },
      ],
      caption:
        "The proof is a single call to <code>kernel_disch</code>. It translates the goal into the " +
        "monoidal category <code>SFinKer</code>, where the tactics of Mathlib deform the left " +
        "diagram into the right one. First, the last swap slides up through <i>η′</i> and " +
        "<i>ξ′</i>, which exchange their places. It then meets the middle swap, and the two " +
        "swaps cancel.",
    },
    {
      lines: PROOF,
      title: "The copy absorbs a swap",
      goals: GOAL,
      L: P_ONE,
      R: P_R,
      moves: [
        { ...DISCH, text: NATURAL, duration: 2400, L: slideFirst },
        { ...DISCH, text: "Commutativity of the copy", duration: 2000, L: absorb },
      ],
      caption:
        "The remaining swap slides up through the two boxes <i>κ</i>. The copy then absorbs it, " +
        "as swapping two copies of the input changes nothing.",
    },
    {
      lines: PROOF,
      title: "A deterministic kernel",
      goals: GOAL,
      L: P_ABS,
      R: P_R,
      moves: [{ ...DISCH, text: "Copy of a deterministic kernel", duration: 2600, L: merge }],
      closes: true,
      final: true,
      caption:
        "As <i>κ</i> is deterministic, applying <i>κ</i> to two copies of the input amounts to " +
        "copying its output. The two boxes <i>κ</i> go up through the copy and merge. The two " +
        "diagrams are now equal. Without the tactics, each move is a lemma of Mathlib, and the " +
        "term must first be reassociated so that the lemma applies. " +
        '<a href="manual/Usage-and-examples/">The manual</a> gives more examples.',
    },
  ];

  /* The diagrams and the goal at the end of each step. */
  for (const s of STEPS) {
    s.moves ??= [];
    let L = s.L;
    let R = s.R;
    let goal = 0;
    for (const m of s.moves) {
      if (m.L) L = m.L(1);
      if (m.R) R = m.R(1);
      if (m.goal !== undefined) goal = m.goal;
    }
    s.end = { L, R, goal };
  }

  /* Rendering of the diagrams. */

  function displayMarkup(_slot, p) {
    let s =
      `<path class="dg-wire" d="M${G.cx} ${G.yIn}V${G.yCopy}"/>` +
      `<text class="dg-type" x="${G.cx + 7}" y="${G.yIn + 16}">X</text>`;
    for (const side of [A, B]) {
      let d = "";
      for (let y = G.yCopy; y <= G.yOut; y += 3) {
        d += `${d ? "L" : "M"}${strandX(p, side, y).toFixed(2)} ${y}`;
      }
      s += `<path class="dg-wire" d="${d}"/>`;
    }
    for (const c of p.cross) {
      // The crossing fades out as the copy absorbs it.
      const vis = smooth(G.yCopy + 6, G.yCopy + 50, c.y) * c.opacity;
      if (vis < 0.01) continue;
      const y = c.y.toFixed(2);
      const types = crossingTypes(p, c.y);
      s +=
        `<ellipse class="dg-hit" data-ref="${types}" cx="${G.cx}" cy="${y}" rx="26" ry="20" ` +
        `opacity="${vis.toFixed(3)}"/>` +
        `<text class="dg-label" x="${G.cx + G.half + 4}" y="${y}" dy="3" ` +
        `opacity="${vis.toFixed(3)}">swap ${types[0]} ${types[1]}</text>`;
    }
    s += `<circle class="dg-copy" data-ref="copy" cx="${G.cx}" cy="${G.yCopy}" r="3.6"/>`;
    // The boxes behind are drawn first. Near the middle, depth enlarges or shrinks a box.
    for (const b of [...p.boxes].sort((u, v) => u.depth - v.depth)) {
      const x = strandX(p, b.side, b.y);
      const scale = 1 + 0.12 * b.depth * (1 - clamp(Math.abs(x - G.cx) / G.half));
      const info = BOXES[b.label];
      s +=
        `<g class="dg-box ${info.cls}" data-ref="${info.ref}" ` +
        `transform="translate(${x.toFixed(2)} ${b.y.toFixed(2)}) scale(${scale.toFixed(3)})">` +
        `<rect x="-18" y="-13" width="36" height="26" rx="6"/><text>${b.label}</text></g>`;
    }
    for (const side of [A, B]) {
      s +=
        `<text class="dg-type mid" x="${strandX(p, side, G.yOut).toFixed(2)}" ` +
        `y="${G.yOut + 20}">${wireType(p, side, G.yOut)}</text>`;
    }
    return s;
  }

  /* Page. */

  const root = document.querySelector("[data-demo]");
  if (!root) return;

  const els = {
    code: root.querySelector("[data-code]"),
    captions: root.querySelector("[data-captions]"),
    goals: root.querySelector("[data-goals]"),
    goalLabel: root.querySelector("[data-goal-label]"),
    move: root.querySelector("[data-move]"),
    count: root.querySelector("[data-count]"),
    dots: root.querySelector("[data-dots]"),
    prev: root.querySelector("[data-prev]"),
    next: root.querySelector("[data-next]"),
    replay: root.querySelector("[data-replay]"),
    figure: root.querySelector(".diagrams"),
    svg: {
      L: root.querySelector('[data-diagram="L"]'),
      R: root.querySelector('[data-diagram="R"]'),
    },
  };

  /* Step of each line of code, or -1. */
  const lineStep = CODE.map((_, i) => STEPS.findIndex((s) => s.lines[0] <= i && i <= s.lines[1]));

  CODE.forEach((text, i) => {
    const s = lineStep[i];
    const el = document.createElement(s >= 0 ? "button" : "div");
    el.className = "line";
    el.innerHTML = highlightCode(text);
    if (s >= 0) {
      el.type = "button";
      el.dataset.step = s;
      el.title = `Step ${s + 1}: ${STEPS[s].title}`;
    }
    els.code.appendChild(el);
  });
  const lineEls = [...els.code.children];

  STEPS.forEach((s, i) => {
    const cap = document.createElement("div");
    cap.innerHTML = `<h3>${s.title}</h3><p>${s.caption}</p>`;
    els.captions.appendChild(cap);

    // The successive goals of the step, and the end of the proof.
    const goal = document.createElement("div");
    goal.innerHTML =
      s.goals
        .map((g) => `<p><span class="turnstile">${g.prefix ?? "⊢"}</span>${highlightGoal(g.text)}</p>`)
        .join("") + '<p class="closed-goal">✓ No goals</p>';
    els.goals.appendChild(goal);

    const li = document.createElement("li");
    li.innerHTML = `<button type="button" aria-label="Step ${i + 1}: ${s.title}"></button>`;
    li.firstChild.addEventListener("click", () => go(i));
    els.dots.appendChild(li);
  });
  const dotEls = [...els.dots.querySelectorAll("button")];

  /* All the statements of the banner share one cell, so that the banner keeps its height. */
  const chipKey = (m) => `${m.name}|${m.eq ?? m.text}`;
  const chips = new Map();
  for (const s of STEPS) {
    for (const m of s.moves) {
      if (chips.has(chipKey(m))) continue;
      const chip = document.createElement("div");
      chip.innerHTML =
        `<code class="move-name">${escape(m.name)}</code>` +
        (m.eq
          ? `<span class="move-eq">${escape(m.eq)}</span>`
          : `<span class="move-eq prose">${escape(m.text)}</span>`);
      els.move.appendChild(chip);
      chips.set(chipKey(m), chip);
    }
  }

  /* Correspondence between the goal and the diagrams. */

  let hoverRef = null;

  function applyHighlight() {
    root.querySelectorAll("[data-ref]").forEach((el) => {
      el.classList.toggle("hl", el.dataset.ref === hoverRef);
    });
  }

  root.addEventListener("mouseover", (e) => {
    const el = e.target.closest("[data-ref]");
    const ref = el ? el.dataset.ref : null;
    if (ref !== hoverRef) {
      hoverRef = ref;
      applyHighlight();
    }
  });
  root.addEventListener("mouseleave", () => {
    hoverRef = null;
    applyHighlight();
  });

  /* Animation. */

  /* Pauses before a move, once its lemma is named, and after it. */
  const HOLD = 700;
  const GAP = 700;
  /* Pause between the last move and the end of the step, where nothing moves. */
  const END = 250;
  let step = 0;
  let raf = 0;
  let timers = [];

  function draw(slot, disp) {
    els.svg[slot].innerHTML = displayMarkup(slot, disp);
    if (hoverRef) applyHighlight();
  }

  function stop() {
    cancelAnimationFrame(raf);
    timers.forEach(clearTimeout);
    timers = [];
  }

  function later(ms, f) {
    timers.push(setTimeout(f, ms));
  }

  function run(duration, frame, done) {
    const t0 = performance.now();
    const tick = (now) => {
      const t = clamp((now - t0) / duration);
      frame(t);
      if (t < 1) raf = requestAnimationFrame(tick);
      else if (done) done();
    };
    raf = requestAnimationFrame(tick);
  }

  /* Shows the goal of index `k` of the current step, or the end of the proof. */
  function setGoal(k) {
    const s = STEPS[step];
    const phases = [...els.goals.children[step].children];
    const closed = k === "closed";
    phases.forEach((p, j) => p.classList.toggle("on", closed ? j === phases.length - 1 : j === k));
    els.goalLabel.textContent = closed ? "Goal" : s.goals[k].label;
  }

  function setClosed(closed) {
    const s = STEPS[step];
    els.figure.classList.toggle("closed", closed && !!s.closes);
    if (closed && s.final) setGoal("closed");
  }

  /* Lights up the tokens of a move in the lines of the current step, and names its lemma. */
  function setMove(m) {
    const s = STEPS[step];
    lineEls.forEach((el, i) => {
      const inStep = s.lines[0] <= i && i <= s.lines[1];
      el.querySelectorAll("[data-tok]").forEach((t) => {
        t.classList.toggle("live", !!m && inStep && m.tokens.includes(t.dataset.tok));
      });
    });
    els.move.classList.toggle("on", !!m);
    // The last statement stays in place while the banner fades out.
    if (m) chips.forEach((chip, key) => chip.classList.toggle("on", key === chipKey(m)));
  }

  function renderText() {
    const s = STEPS[step];
    lineEls.forEach((el, i) => {
      el.classList.toggle("current", s.lines[0] <= i && i <= s.lines[1]);
      el.classList.toggle("ahead", i >= CONTEXT && i > s.lines[1]);
    });
    [...els.captions.children].forEach((el, i) => el.classList.toggle("on", i === step));
    [...els.goals.children].forEach((el, i) => el.classList.toggle("on", i === step));
    els.count.textContent = `Step ${step + 1} of ${STEPS.length}`;
    dotEls.forEach((el, i) => {
      el.classList.toggle("done", i < step);
      if (i === step) el.setAttribute("aria-current", "step");
      else el.removeAttribute("aria-current");
    });
    els.prev.disabled = step === 0;
    const last = step === STEPS.length - 1;
    els.next.textContent = last ? "Restart" : "Next";
    els.next.classList.toggle("restart", last);
    els.replay.hidden = !s.moves.length || reduceMotion.matches;
  }

  /* Plays the moves of the current step from the one of index `k`, then closes the step. */
  function play(k) {
    const s = STEPS[step];
    if (k >= s.moves.length) {
      setMove(null);
      setClosed(true);
      return;
    }
    const m = s.moves[k];
    setMove(m);
    if (m.goal !== undefined) setGoal(m.goal);
    later(HOLD, () =>
      run(
        m.duration,
        (t) => {
          if (m.L) draw("L", m.L(t));
          if (m.R) draw("R", m.R(t));
        },
        () => later(k + 1 < s.moves.length ? GAP : END, () => play(k + 1)),
      ),
    );
  }

  /*
   * Shows a step. Its lines, its goal and its diagrams appear at once: only the moves are animated.
   * Going forward, the moves are then played. Going backward, the step is shown as it ends.
   */
  function enter(i, { backward = false } = {}) {
    stop();
    root.classList.add("instant");
    const focused = document.activeElement;
    step = i;
    renderText();
    // A disabled button loses the focus. Give it to the other one.
    if (focused === els.prev && els.prev.disabled) els.next.focus({ preventScroll: true });
    setMove(null);
    setClosed(false);

    const s = STEPS[i];
    const atEnd = backward || reduceMotion.matches;
    setGoal(atEnd ? s.end.goal : 0);
    draw("L", atEnd ? s.end.L : s.L);
    draw("R", atEnd ? s.end.R : s.R);
    if (atEnd) setClosed(true);
    // The changes above are applied without transition before the transitions come back.
    void root.offsetWidth;
    root.classList.remove("instant");
    if (!atEnd) later(400, () => play(0));
  }

  function go(i) {
    const target = clamp(i, 0, STEPS.length - 1);
    if (target === step) return;
    enter(target, { backward: target < step });
  }

  els.prev.addEventListener("click", () => go(step - 1));
  els.next.addEventListener("click", () => go(step === STEPS.length - 1 ? 0 : step + 1));
  els.replay.addEventListener("click", () => enter(step));
  els.code.addEventListener("click", (e) => {
    const line = e.target.closest("[data-step]");
    if (line) go(Number(line.dataset.step));
  });

  /*
   * The arrow keys move through the proof whenever the demonstration is on screen, wherever the
   * focus is, even outside the demonstration. Fields where the arrows move a cursor keep them.
   */
  function onScreen() {
    const r = root.getBoundingClientRect();
    const visible = Math.min(r.bottom, window.innerHeight) - Math.max(r.top, 0);
    return visible > Math.min(240, r.height * 0.3);
  }

  document.addEventListener("keydown", (e) => {
    if (e.key !== "ArrowLeft" && e.key !== "ArrowRight") return;
    if (e.defaultPrevented || e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    const t = e.target;
    if (t instanceof Element && t.closest("input, textarea, select, [contenteditable]")) return;
    if (!onScreen()) return;
    go(step + (e.key === "ArrowRight" ? 1 : -1));
    e.preventDefault();
  });

  renderText();
  setGoal(0);
  draw("L", STEPS[0].L);
  draw("R", STEPS[0].R);
})();
