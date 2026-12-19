/*
 * Interactive proof of the home page: the reversibility of data augmentation, Lemma 2.3.5 of
 * R. Douc, E. Moulines, P. Priouret and P. Soulier, Markov Chains, Springer, 2018, as in the
 * manual. Each step shows lines of the proof, the goal that they prove and the string diagrams of
 * the two sides of this goal. The tactics of a step are played one by one. A rewrite replaces a
 * part of the diagram, and `kernel_disch` proves the steps that only deform the diagram.
 */
(() => {
  "use strict";

  const reduceMotion = window.matchMedia("(prefers-reduced-motion: reduce)");

  /* Lean code. */

  const CODE = [
    "variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]",
    "",
    "example (π : Measure X) (R : Kernel X Y) (ν : Measure Y) (S : Kernel Y X)",
    "    [IsProbabilityMeasure π] [IsMarkovKernel R]",
    "    [IsProbabilityMeasure ν] [IsMarkovKernel S]",
    "    (bayes : π ⊗ₘ R = swap Y X ∘ₘ (ν ⊗ₘ S)) :",
    "    swap X X ∘ₘ (π ⊗ₘ (S ∘ₖ R)) = π ⊗ₘ (S ∘ₖ R) := by",
    "  have key : π ⊗ₘ (S ∘ₖ R) = (S ×ₖ S) ∘ₘ ν := by",
    "    calc π ⊗ₘ (S ∘ₖ R)",
    "    _ = (Kernel.id ∥ₖ S) ∘ₘ (π ⊗ₘ R) := by",
    "      measure_kernel; kernel_disch",
    "    _ = (Kernel.id ∥ₖ S) ∘ₘ (swap Y X ∘ₘ (ν ⊗ₘ S)) := by rw [bayes]",
    "    _ = (S ×ₖ S) ∘ₘ ν := by",
    "      measure_kernel; kernel_disch",
    "  rw [key]",
    "  measure_kernel; kernel_disch",
  ];

  /* Lines that are always shown in full, before the proof. */
  const CONTEXT = 2;

  const escape = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

  /* The tactics and the hypotheses are tokens, which light up while they are played. */
  const CODE_RE = new RegExp(
    [
      "\\b(variable|example|have|calc|by)\\b",
      "\\b(rw|measure_kernel|kernel_disch)\\b",
      "\\b(R)\\b",
      "\\b(S)\\b",
      "\\[(bayes|key)\\]",
    ].join("|"),
    "g",
  );

  function highlightCode(line) {
    return escape(line).replace(CODE_RE, (m, kw, tac, r, s, hyp) => {
      if (kw) return `<span class="kw">${m}</span>`;
      if (tac) return `<span class="tac tok" data-tok="${m}">${m}</span>`;
      if (r) return `<span class="t-r">${m}</span>`;
      if (s) return `<span class="t-s">${m}</span>`;
      return `[<span class="tok" data-tok="${hyp}">${hyp}</span>]`;
    });
  }

  /* The parts of a goal that have a counterpart in the diagrams. */
  const GOAL_REFS = { "swap X X": "XX", "swap Y X": "YX", π: "pi", ν: "nu", R: "R", S: "S" };
  const GOAL_RE = /swap X X|swap Y X|π|ν|\bR\b|\bS\b/g;

  function highlightGoal(goal) {
    return escape(goal).replace(GOAL_RE, (m) => {
      const cls = m === "R" ? ' class="t-r"' : m === "S" ? ' class="t-s"' : "";
      return `<span${cls} data-ref="${GOAL_REFS[m]}">${m}</span>`;
    });
  }

  /* Geometry of the diagrams, in the units of their viewBox. */

  const G = {
    W: 200, H: 440, cx: 100, half: 40,
    yState: 40, yCopy: 100, open: 34, cr: 28,
    r1: 162, c1: 216, r2: 298, c2: 360, yOut: 408,
    // A crossing above the copy is absorbed by it.
    yAbs: 50,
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
   * turn, so that they exchange their sides.
   */
  function strandX(p, side, y) {
    if (y <= G.yCopy) return G.cx;
    const open = smooth(G.yCopy, G.yCopy + G.open, y);
    let phase = 0;
    for (const cy of p.cross) phase += smooth(cy - G.cr, cy + G.cr, y);
    return G.cx + side * G.half * open * Math.cos(Math.PI * phase);
  }

  const STATES = { pi: { label: "π", type: "X" }, nu: { label: "ν", type: "Y" } };
  /* Output type of each box. */
  const OUTPUT = { R: "Y", S: "X" };
  /* A box on a strand. When two boxes meet, the one of larger depth passes in front. */
  const box = (label, side, y, depth = 0) => ({ label, side, y, depth });

  /* Type of the wire of a strand at height `y`: the output type of the last box above. */
  function wireType(p, side, y) {
    let type = STATES[p.state].type;
    let top = -Infinity;
    for (const b of p.boxes) {
      if (b.side === side && b.y < y && b.y > top) {
        type = OUTPUT[b.label];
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

  /* π ⊗ₘ (S ∘ₖ R), drawn as (Kernel.id ∥ₖ S) ∘ₘ (π ⊗ₘ R). */
  const P_M = { state: "pi", cross: [], boxes: [box("R", B, G.r1), box("S", B, G.r2)] };
  const P_LM = { ...P_M, cross: [G.c2] };
  /* (Kernel.id ∥ₖ S) ∘ₘ (swap Y X ∘ₘ (ν ⊗ₘ S)). After the crossing, the strand A is on the right. */
  const P_M2 = { state: "nu", cross: [G.c1], boxes: [box("S", B, G.r1), box("S", A, G.r2)] };
  /* (S ×ₖ S) ∘ₘ ν. */
  const P_M3 = { state: "nu", cross: [], boxes: [box("S", A, G.r2), box("S", B, G.r2)] };
  const P_LM3 = { ...P_M3, cross: [G.c2] };

  /* Frames around parts of the diagrams, which show the parentheses of the terms. */
  const frame = (y0, y1, label) => ({ y0, y1, label });
  const F = {
    sr: frame(142, 318, "S ∘ₖ R"),
    pir: frame(4, 186, "π ⊗ₘ R"),
    idS: frame(274, 318, "Kernel.id ∥ₖ S"),
    bayes: frame(4, 256, "swap Y X ∘ₘ (ν ⊗ₘ S)"),
    piSR: frame(4, 322, "π ⊗ₘ (S ∘ₖ R)"),
    key: frame(4, 322, "(S ×ₖ S) ∘ₘ ν"),
  };

  /* A display is a list of layers, each a pose of the diagram, and a list of frames. */
  const show = (pose, regions = []) => ({ layers: [{ pose, opacity: 1 }], regions });
  const fade = (f, opacity) => ({ ...f, opacity });

  /* A frame that moves from `a` to `b`. Its label changes halfway. */
  function frameAt(a, b, e) {
    if (e >= 1) return [frame(b.y0, b.y1, b.label)];
    const y0 = lerp(a.y0, b.y0, e);
    const y1 = lerp(a.y1, b.y1, e);
    if (a.label === b.label) return [{ y0, y1, label: a.label }];
    return [
      { y0, y1, label: a.label, labelOpacity: 1 - smooth(0.2, 0.55, e) },
      { y0, y1, label: b.label, rect: false, labelOpacity: smooth(0.45, 0.8, e) },
    ];
  }

  /*
   * A rewrite: the framed part of the diagram, above the height `split`, is replaced. The rest does
   * not move.
   */
  function rewrite(from, to, split, fa, fb) {
    return (t) => {
      if (t >= 1) return show(to, [fb]);
      const e = ease(t);
      return {
        layers: [
          { pose: from, opacity: 1 - smooth(0.4, 1, e), clip: [-40, split] },
          { pose: to, opacity: smooth(0, 0.6, e), clip: [-40, split] },
          { pose: to, opacity: 1, clip: [split, G.H + 40] },
        ],
        regions: frameAt(fa, fb, e),
      };
    };
  }

  /* The moves, with the tokens of the code that they play and what they do. */
  const DISCH = { tokens: ["measure_kernel", "kernel_disch"], name: "measure_kernel; kernel_disch" };
  const SAME = "The two sides have the same diagram.";
  const ABSORB = "Commutativity of the copy: it absorbs the crossing.";

  /* Last line of `key`: the first S slides through the crossing, then the copy absorbs it. */
  const nuPose = (cy, boxes) => ({ state: "nu", cross: [cy], boxes });
  const slideS = (t) =>
    show(nuPose(G.c1, [box("S", B, lerp(G.r1, G.r2, ease(t))), box("S", A, G.r2)]));
  const absorbYX = (t) =>
    show(nuPose(lerp(G.c1, G.yAbs, ease(t)), [box("S", B, G.r2), box("S", A, G.r2)]));

  /*
   * Symmetry: the crossing slides up through the two boxes S, which exchange their places, then
   * the copy absorbs it. The box on the right passes in front of the other one.
   */
  const symPose = (cy) => ({
    state: "nu",
    cross: [cy],
    boxes: [box("S", A, G.r2, -1), box("S", B, G.r2, 1)],
  });
  const crossUp = (t) => show(symPose(lerp(G.c2, G.c1, ease(t))));
  const absorbXX = (t) => show(symPose(lerp(G.c1, G.yAbs, ease(t))));

  /* Steps of the proof. */

  const GOAL_CALC = "Goal of the calc step";

  const STEPS = [
    {
      lines: [2, 6],
      title: "The statement",
      goals: [{ label: "Goal", text: "swap X X ∘ₘ (π ⊗ₘ (S ∘ₖ R)) = π ⊗ₘ (S ∘ₖ R)" }],
      L: show(P_LM),
      R: show(P_M),
      caption:
        "A data augmentation algorithm samples a distribution <i>π</i> on <i>X</i>. From a state " +
        "<i>x</i>, it draws <i>y</i> from <i>R</i>(<i>x</i>,&nbsp;·), then the next state <i>x′</i> " +
        "from <i>S</i>(<i>y</i>,&nbsp;·). The hypothesis <code>bayes</code> states that <i>S</i> is the " +
        "posterior of <i>R</i>, and <i>ν</i> is the law of <i>y</i>. The chain is reversible if the " +
        "law of (<i>x</i>, <i>x′</i>) is symmetric. In the diagrams, read from top to bottom, the " +
        "dot copies <i>x</i> and the crossing swaps the two outputs.",
    },
    {
      lines: [7, 8],
      title: "The computation of the book",
      goals: [{ label: "Goal of key", text: "π ⊗ₘ (S ∘ₖ R) = (S ×ₖ S) ∘ₘ ν" }],
      L: show(P_M),
      R: show(P_M3),
      caption:
        "The proof of the book computes the law of (<i>x</i>, <i>x′</i>). On the left, as in the " +
        "algorithm, <i>x</i> has law <i>π</i>, one copy of <i>x</i> is kept, and the other goes " +
        "through <i>R</i> then <i>S</i> to give <i>x′</i>. The calculation shows that this is also " +
        "the law of two independent draws from <i>S</i>(<i>y</i>,&nbsp;·), where <i>y</i> has law " +
        "<i>ν</i>. On the right, the copy of <i>y</i> feeds two boxes <i>S</i>. This diagram is " +
        "symmetric, which will prove the lemma.",
    },
    {
      lines: [9, 10],
      title: "Parentheses",
      goals: [{ label: GOAL_CALC, text: "π ⊗ₘ (S ∘ₖ R) = (Kernel.id ∥ₖ S) ∘ₘ (π ⊗ₘ R)" }],
      L: show(P_M, [F.sr]),
      R: show(P_M, [F.pir, F.idS]),
      moves: [
        {
          ...DISCH,
          text: SAME,
          duration: 900,
          L: (t) => (t >= 1 ? show(P_M) : show(P_M, [fade(F.sr, 1 - ease(t))])),
          R: (t) =>
            t >= 1 ? show(P_M) : show(P_M, [fade(F.pir, 1 - ease(t)), fade(F.idS, 1 - ease(t))]),
        },
      ],
      closes: true,
      caption:
        "The first line only moves parentheses, which the frames show. The two sides have the " +
        "same diagram. The tactic <code>measure_kernel</code> sees the measures as kernels, and " +
        "<code>kernel_disch</code> proves the equality. Such structural steps are invisible on " +
        "paper, and take a chain of rewrites without the tactics.",
    },
    {
      lines: [11, 11],
      title: "Bayes’ formula",
      goals: [
        {
          label: GOAL_CALC,
          text: "(Kernel.id ∥ₖ S) ∘ₘ (π ⊗ₘ R) = (Kernel.id ∥ₖ S) ∘ₘ (swap Y X ∘ₘ (ν ⊗ₘ S))",
        },
      ],
      L: show(P_M, [F.pir]),
      R: show(P_M2, [F.bayes]),
      moves: [
        {
          tokens: ["rw", "bayes"],
          name: "rw [bayes]",
          eq: "π ⊗ₘ R = swap Y X ∘ₘ (ν ⊗ₘ S)",
          duration: 1200,
          L: rewrite(P_M, P_M2, 250, F.pir, F.bayes),
        },
      ],
      closes: true,
      caption:
        "This is the only step that uses the hypothesis. The rewrite replaces " +
        "<code>π ⊗ₘ R</code>, which draws <i>x</i> then <i>y</i>, by " +
        "<code>swap Y X ∘ₘ (ν ⊗ₘ S)</code>, which draws <i>y</i> then <i>x</i>. In the diagram, the " +
        "framed part is replaced and the rest does not move.",
    },
    {
      lines: [12, 13],
      title: "A deformation",
      goals: [{ label: GOAL_CALC, text: "(Kernel.id ∥ₖ S) ∘ₘ (swap Y X ∘ₘ (ν ⊗ₘ S)) = (S ×ₖ S) ∘ₘ ν" }],
      L: show(P_M2),
      R: show(P_M3),
      moves: [
        { ...DISCH, text: "Naturality of the swap: S slides through the crossing.", duration: 2600, L: slideS },
        { ...DISCH, text: ABSORB, duration: 2400, L: absorbYX },
      ],
      closes: true,
      caption:
        "The last line deforms the diagram, and <code>kernel_disch</code> finds the deformation. " +
        "The first <i>S</i> slides through the crossing, then the copy absorbs the crossing, as " +
        "swapping two copies of <i>y</i> changes nothing. Without the tactics, this line takes " +
        "seven lemmas of Mathlib.",
    },
    {
      lines: [14, 14],
      title: "Rewriting the goal",
      goals: [
        { label: "Goal", text: "swap X X ∘ₘ (π ⊗ₘ (S ∘ₖ R)) = π ⊗ₘ (S ∘ₖ R)" },
        { label: "Goal", text: "swap X X ∘ₘ ((S ×ₖ S) ∘ₘ ν) = (S ×ₖ S) ∘ₘ ν" },
      ],
      L: show(P_LM, [F.piSR]),
      R: show(P_M, [F.piSR]),
      moves: [
        {
          tokens: ["rw", "key"],
          name: "rw [key]",
          eq: "π ⊗ₘ (S ∘ₖ R) = (S ×ₖ S) ∘ₘ ν",
          duration: 1200,
          goal: 1,
          L: rewrite(P_LM, P_LM3, 326, F.piSR, F.key),
          R: rewrite(P_M, P_M3, 326, F.piSR, F.key),
        },
      ],
      caption:
        "The equality <code>key</code> rewrites both sides of the goal. In the diagrams, the " +
        "framed part is replaced. The left-hand side is now the right-hand side followed by the " +
        "swap of the two outputs.",
    },
    {
      lines: [15, 15],
      title: "Symmetry",
      goals: [{ label: "Goal", text: "swap X X ∘ₘ ((S ×ₖ S) ∘ₘ ν) = (S ×ₖ S) ∘ₘ ν" }],
      L: show(P_LM3),
      R: show(P_M3),
      moves: [
        {
          ...DISCH,
          text: "Naturality of the swap: the crossing slides up through the two boxes S.",
          duration: 3200,
          L: crossUp,
        },
        { ...DISCH, text: ABSORB, duration: 2400, L: absorbXX },
      ],
      closes: true,
      final: true,
      caption:
        "Swapping two independent draws from <i>S</i>(<i>y</i>,&nbsp;·) changes nothing. The crossing " +
        "slides up through the two boxes <i>S</i>, which exchange their places, and the copy " +
        "absorbs it. Again, <code>kernel_disch</code> finds this deformation. " +
        '<a href="manual/Calculational-proofs/">The manual</a> details this proof.',
    },
  ];

  /* The displays and the goal at the end of each step. */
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

  function poseMarkup(p) {
    const st = STATES[p.state];
    let s = `<path class="dg-wire" d="M${G.cx} ${G.yState + 14}V${G.yCopy}"/>`;
    for (const side of [A, B]) {
      let d = "";
      for (let y = G.yCopy; y <= G.yOut; y += 3) {
        d += `${d ? "L" : "M"}${strandX(p, side, y).toFixed(2)} ${y}`;
      }
      s += `<path class="dg-wire" d="${d}"/>`;
    }
    for (const cy of p.cross) {
      // The crossing fades out as the copy absorbs it.
      const vis = smooth(G.yCopy + 6, G.yCopy + 50, cy);
      if (vis < 0.01) continue;
      const y = cy.toFixed(2);
      const types = crossingTypes(p, cy);
      s +=
        `<ellipse class="dg-hit" data-ref="${types}" cx="${G.cx}" cy="${y}" rx="26" ry="20" ` +
        `opacity="${vis.toFixed(3)}"/>` +
        `<text class="dg-label" x="${G.cx + G.half + 3}" y="${y}" dy="3" ` +
        `opacity="${vis.toFixed(3)}">swap ${types[0]} ${types[1]}</text>`;
    }
    s += `<circle class="dg-copy" data-ref="copy" cx="${G.cx}" cy="${G.yCopy}" r="3.6"/>`;
    // The boxes behind are drawn first. Near the middle, depth enlarges or shrinks a box.
    for (const b of [...p.boxes].sort((u, v) => u.depth - v.depth)) {
      const x = strandX(p, b.side, b.y);
      const scale = 1 + 0.12 * b.depth * (1 - clamp(Math.abs(x - G.cx) / G.half));
      s +=
        `<g class="dg-box ${b.label.toLowerCase()}" data-ref="${b.label}" ` +
        `transform="translate(${x.toFixed(2)} ${b.y.toFixed(2)}) scale(${scale.toFixed(3)})">` +
        `<rect x="-18" y="-13" width="36" height="26" rx="6"/><text>${b.label}</text></g>`;
    }
    s +=
      `<g class="dg-state" data-ref="${p.state}" transform="translate(${G.cx} ${G.yState})">` +
      `<rect x="-22" y="-14" width="44" height="28" rx="7"/><text>${st.label}</text></g>` +
      `<text class="dg-type" x="${G.cx + 7}" y="${(G.yState + 14 + G.yCopy) / 2 + 4}">${st.type}</text>`;
    for (const side of [A, B]) {
      s +=
        `<text class="dg-type mid" x="${strandX(p, side, G.yOut).toFixed(2)}" ` +
        `y="${G.yOut + 20}">X</text>`;
    }
    return s;
  }

  /* The frames are drawn under the diagram, and their labels above it. */
  function frameRect(r) {
    const opacity = r.opacity ?? 1;
    if (r.rect === false || opacity <= 0.001) return "";
    return (
      `<rect class="dg-region" x="10" y="${r.y0.toFixed(2)}" width="180" ` +
      `height="${(r.y1 - r.y0).toFixed(2)}" rx="12" opacity="${opacity.toFixed(3)}"/>`
    );
  }

  function frameLabel(r) {
    const opacity = (r.labelOpacity ?? 1) * (r.opacity ?? 1);
    if (opacity <= 0.001) return "";
    return (
      `<text class="dg-region-label" x="18" y="${(r.y0 + 13).toFixed(2)}" ` +
      `opacity="${opacity.toFixed(3)}">${escape(r.label)}</text>`
    );
  }

  function displayMarkup(slot, disp) {
    let defs = "";
    let body = disp.regions.map(frameRect).join("");
    disp.layers.forEach((l, i) => {
      if (l.opacity <= 0.001) return;
      let attrs = "";
      if (l.clip) {
        const id = `dg-${slot}-clip-${i}`;
        defs +=
          `<clipPath id="${id}"><rect x="-40" y="${l.clip[0]}" width="${G.W + 80}" ` +
          `height="${l.clip[1] - l.clip[0]}"/></clipPath>`;
        attrs += ` clip-path="url(#${id})"`;
      }
      if (l.opacity < 0.999) attrs += ` opacity="${l.opacity.toFixed(3)}"`;
      body += `<g${attrs}>${poseMarkup(l.pose)}</g>`;
    });
    body += disp.regions.map(frameLabel).join("");
    return (defs ? `<defs>${defs}</defs>` : "") + body;
  }

  const sameLayer = (a, b) =>
    a.pose === b.pose && a.opacity === b.opacity && String(a.clip) === String(b.clip);
  const sameRegion = (a, b) =>
    a.y0 === b.y0 &&
    a.y1 === b.y1 &&
    a.label === b.label &&
    a.rect === b.rect &&
    a.opacity === b.opacity &&
    a.labelOpacity === b.labelOpacity;

  /*
   * Transition between two displays. The new parts appear before the old ones fade out, so that
   * the parts common to both displays stay in full.
   */
  function mix(from, to, t) {
    const fadeIn = smooth(0, 0.55, t);
    const fadeOut = 1 - smooth(0.45, 1, t);
    const layers = [];
    const regions = [];
    for (const l of from.layers) {
      const kept = to.layers.some((m) => sameLayer(l, m));
      layers.push(kept ? l : { ...l, opacity: l.opacity * fadeOut });
    }
    for (const l of to.layers) {
      if (!from.layers.some((m) => sameLayer(l, m))) {
        layers.push({ ...l, opacity: l.opacity * fadeIn });
      }
    }
    for (const r of from.regions) {
      const kept = to.regions.some((m) => sameRegion(r, m));
      regions.push(kept ? r : { ...r, opacity: (r.opacity ?? 1) * fadeOut });
    }
    for (const r of to.regions) {
      if (!from.regions.some((m) => sameRegion(r, m))) {
        regions.push({ ...r, opacity: (r.opacity ?? 1) * fadeIn });
      }
    }
    return { layers, regions };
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
  const HOLD = 500;
  const GAP = 700;
  /* Pause between the last move and the end of the step, where nothing moves. */
  const END = 250;
  const shown = { L: null, R: null };
  let step = 0;
  let raf = 0;
  let timers = [];

  function draw(slot, disp) {
    shown[slot] = disp;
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
    els.next.textContent = step === STEPS.length - 1 ? "Restart ↺" : "Next →";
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
   * Shows a step. Going forward, the diagrams first become the two sides of its goal, then its
   * moves are played. Going backward, the step is shown as it ends.
   */
  function enter(i, { backward = false, replay = false } = {}) {
    stop();
    const focused = document.activeElement;
    step = i;
    renderText();
    // A disabled button loses the focus. Give it to the other one.
    if (focused === els.prev && els.prev.disabled) els.next.focus({ preventScroll: true });
    setMove(null);
    setClosed(false);

    const s = STEPS[i];
    const animate = !reduceMotion.matches;
    const atEnd = backward || !animate;
    setGoal(atEnd ? s.end.goal : 0);
    const L = atEnd ? s.end.L : s.L;
    const R = atEnd ? s.end.R : s.R;
    const afterFade = () => {
      if (atEnd) setClosed(true);
      else later(400, () => play(0));
    };

    if (!animate || replay) {
      draw("L", L);
      draw("R", R);
      afterFade();
      return;
    }
    const fromL = shown.L;
    const fromR = shown.R;
    run(
      backward ? 320 : 600,
      (t) => {
        draw("L", mix(fromL, L, t));
        draw("R", mix(fromR, R, t));
      },
      () => {
        draw("L", L);
        draw("R", R);
        afterFade();
      },
    );
  }

  function go(i) {
    const target = clamp(i, 0, STEPS.length - 1);
    if (target === step) return;
    enter(target, { backward: target < step });
  }

  els.prev.addEventListener("click", () => go(step - 1));
  els.next.addEventListener("click", () => go(step === STEPS.length - 1 ? 0 : step + 1));
  els.replay.addEventListener("click", () => enter(step, { replay: true }));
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
