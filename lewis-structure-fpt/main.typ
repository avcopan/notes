#import "/lib.typ": *
#show: note


= Lewis Structures by Fixed-Parameter Tractable Search


// ============================================================================
== Part I: Tree Decompositions
// ============================================================================

_Goal:_ define treewidth, show that a graph of small treewidth has small separators, and construct tree decompositions by eliminating vertices.

// Source: Sebastian Wild, Advanced Algorithms (Winter 2026-27), 6-8 "Tree Decompositions and Separators".
// https://youtu.be/8O9WGVBn5eI (separation lemma from 17:17)
// and 6-9 "Treewidth Properties", https://youtu.be/A9MD4C6_IcQ (elimination orderings from 3:41)
This part follows Wild's lectures #link("https://youtu.be/8O9WGVBn5eI")["Tree Decompositions and Separators"] (Definition 6.3 and Lemma 6.4) and #link("https://youtu.be/A9MD4C6_IcQ")["Treewidth Properties"] (Theorem 6.5).

#definition(
  [
    A _tree decomposition_ of a graph $G = (V, E)$ is a tree $T$ with a _bag_ $B_t subset.eq V$ for every node $t$ of $T$, such that
    #enum(
      numbering: n => [(T#n)],
      [every vertex lies in some bag,],
      [for every edge ${u, v} in E$, some bag contains both $u$ and $v$,],
      [for every vertex $v$, the bags containing $v$ form a _connected_ subtree of $T$.],
    )
    Its _width_ is $max_t abs(B_t) - 1$.
    The _treewidth_ $op("tw")(G)$ is the minimum width of a tree decomposition of $G$.
  ],
  title: "Tree Decomposition, Treewidth",
) <def:tree-decomposition>

#remark(
  [
    A single bag $B = V$ always works, so $op("tw")(G) <= n - 1$ with $n = abs(V)$.
    The question is how _small_ the bags can be.
    The "$-1$" is cosmetic: it gives trees (with at least one edge) treewidth 1.
  ],
) <rem:treewidth-bounds>

#lemma(
  [
    Let $t t'$ be an edge of $T$.
    Removing it splits $T$ into two trees, $T_1 in.rev t$ and $T_2 in.rev t'$.
    Let $V_i$ be the set of vertices in the bags of $T_i$, and let $S = B_t inter B_(t')$.
    Then $G$ has no edge between $V_1 without S$ and $V_2 without S$.
  ],
  title: "Separation",
  proof: [
    Let $u in V_1 without S$ and $v in V_2 without S$, and suppose ${u, v} in E$.
    By (T2), some bag $B_s$ contains both $u$ and $v$.
    Suppose $s$ is in $T_1$; the other case is the same with $u$ and $v$ swapped.
    Then $v$ is in a bag of $T_1$, namely $B_s$, and also in a bag of $T_2$, since $v in V_2$.
    By (T3), the bags containing $v$ are connected in $T$, and $t t'$ is the only edge joining $T_1$ to $T_2$.
    So $v$ is in both $B_t$ and $B_(t')$, which means $v in S$, a contradiction.
  ],
  proof-style: "inline",
) <lem:separation>

// Drawing helpers for the figures.
#let vertex(x, y, name, fill) = place(
  dx: x - 9pt, dy: y - 9pt,
  circle(radius: 9pt, fill: fill, stroke: 0.8pt, align(center + horizon, name)),
)
#let bag(x, y, name, label) = {
  place(dx: x - 18pt, dy: y - 9pt, rect(
    width: 36pt, height: 18pt, radius: 4pt, fill: luma(235), stroke: 0.8pt, inset: 0pt,
    align(center + horizon, name),
  ))
  place(dx: x - 18pt, dy: y - 21pt, box(width: 36pt, align(center, text(size: 7pt, label))))
}
#let edge(a, b, ..style) = place(line(start: a, end: b, ..style))

#figure(
  box(width: 330pt, height: 66pt, {
    set align(top + left)
    let (blue, red, green) = (rgb("#cfd3ee"), rgb("#e0a99c"), rgb("#cbe6c0"))
    let (x1, x2, x3, y1, y2) = (10pt, 50pt, 90pt, 12pt, 52pt)
    // The graph
    for y in (y1, y2) { edge((x1, y), (x3, y)) }
    for x in (x1, x2, x3) { edge((x, y1), (x, y2)) }
    vertex(x1, y1, $a$, blue)
    vertex(x2, y1, $b$, red)
    vertex(x3, y1, $c$, green)
    vertex(x1, y2, $d$, blue)
    vertex(x2, y2, $e$, red)
    vertex(x3, y2, $f$, green)
    // Its tree decomposition
    let y = 32pt
    edge((150pt, y), (204pt, y))
    edge((204pt, y), (258pt, y), stroke: (paint: rgb("#8b0000"), thickness: 1.5pt, dash: "dashed"))
    edge((258pt, y), (312pt, y))
    bag(150pt, y, $a b d$, [1])
    bag(204pt, y, $b d e$, [2])
    bag(258pt, y, $b c e$, [3])
    bag(312pt, y, $c e f$, [4])
    place(dx: 201pt, dy: y + 15pt, box(width: 60pt, align(center, $S = {b, e}$)))
  }),
  caption: [
    A graph and a tree decomposition of it, of width 2.
    Cutting the edge between bags 2 and 3 gives $V_1 = {a, b, d, e}$ and $V_2 = {b, c, e, f}$.
    Removing $S = {b, e}$ from the graph separates ${a, d}$ from ${c, f}$.
  ],
) <fig:separation>

@lem:separation applies to _every_ edge of $T$, as in @fig:separation, so small width means small separators everywhere, and recursively.

#definition(
  [
    _Eliminating_ a vertex $v$ means making its neighbours a _clique_ (joining every pair of them by an edge), then deleting $v$.
    An _elimination ordering_ eliminates all vertices one by one.
    Its _width_ is the maximum degree of a vertex at the moment it is eliminated.
  ],
  title: "Elimination Ordering",
) <def:elimination-ordering>

#figure(
  box(width: 230pt, height: 90pt, {
    set align(top + left)
    let dark-red = rgb("#8b0000")
    // Before
    let (x, y, v, z) = ((10pt, 12pt), (80pt, 12pt), (45pt, 42pt), (45pt, 78pt))
    edge(x, y)
    for u in (x, y, z) { edge(v, u) }
    vertex(..x, $x$, white)
    vertex(..y, $y$, white)
    vertex(..v, $v$, rgb("#e0a99c"))
    vertex(..z, $z$, white)
    place(dx: 100pt, dy: 34pt, box(width: 30pt, align(center, text(size: 16pt, fill: dark-red, $arrow.r$))))
    // After
    let (x, y, z) = ((150pt, 12pt), (220pt, 12pt), (185pt, 78pt))
    edge(x, y)
    for u in (x, y) { edge(u, z, stroke: (paint: dark-red, dash: "dashed")) }
    vertex(..x, $x$, white)
    vertex(..y, $y$, white)
    vertex(..z, $z$, white)
  }),
  caption: [
    Eliminating $v$, which has degree 3.
    The dashed edges are its _fill-in_: the edges added to make ${x, y, z}$ a clique.
  ],
) <fig:elimination>

#theorem(
  [
    $op("tw")(G)$ is the minimum width over all elimination orderings of $G$.
  ],
  title: "Treewidth by Elimination",
  proof: [
    Each direction turns one object into the other without increasing the width.

    _Ordering to decomposition._
    When $v$ is eliminated, create the bag $B_v$ containing $v$ and its current neighbours, so that $abs(B_v) - 1$ is the degree of $v$ at that moment.
    Join $B_v$ to $B_w$, where $w$ is the first of those neighbours to be eliminated later (if there are none, join $B_v$ to any later bag).
    (T1) holds because $v in B_v$, and (T2) because an edge is in the bag of whichever endpoint is eliminated first.
    For (T3), let $u in B_v$ with $u != v$.
    Either $u = w$, or the clique step made $u$ a neighbour of $w$; both ways, $u in B_w$.
    Repeating this leads from any bag containing $u$ to $B_u$, through bags that all contain $u$, so these bags are connected.

    _Decomposition to ordering._
    Repeatedly eliminate a vertex $v$ that occurs in a leaf bag $B$ only.
    If there is none, then by (T3) every vertex of $B$ is also in the adjacent bag, so $B$ can be dropped.
    By (T2), all neighbours of $v$ are in $B$, so its degree is at most $abs(B) - 1$.
    The clique edges also lie within $B$, so removing $v$ from $B$ leaves a tree decomposition of the remaining graph.
  ],
  proof-style: "inline",
) <thm:elimination>

#remark(
  [
    Good heuristics are to always eliminate a vertex of minimum degree, or one of minimum fill-in (@fig:elimination).
    Neither always finds an optimal ordering.
  ],
) <rem:elimination-heuristics>
