#import "/lib.typ": *
#show: note
#set page(margin: (left: 2cm, right: 5cm, y: 2cm), numbering: "1") // wide margin for handwriting
#proof-mode.update("inline")

// Claude's draft (2026-12-22), written to be read and marked up on paper.
// avcopan's own version is a separate note: lewis-structure-fpt/main.typ.
// The recurrences and the trace back were checked against brute-force enumeration
// (formate, benzene, and 44 small random graphs with tied scores).

#let nothing = sym.emptyset
#let vertex(x, y, name, fill: white) = place(
  dx: x - 9pt, dy: y - 9pt,
  circle(radius: 9pt, fill: fill, stroke: 0.8pt, inset: 0pt, align(center + horizon, name)),
)
#let bag(x, y, name, label: none, w: 40pt) = {
  place(dx: x - w / 2, dy: y - 9pt, rect(
    width: w, height: 18pt, radius: 4pt, fill: luma(235), stroke: 0.8pt, inset: 0pt,
    align(center + horizon, name),
  ))
  if label != none {
    place(dx: x - w / 2 - 10pt, dy: y - 20pt, box(width: w + 20pt, align(center, text(size: 7pt, label))))
  }
}
#let edge(a, b, ..style) = place(line(start: a, end: b, ..style))


= Lewis Structures by Dynamic Programming (Claude's Draft)

This note follows one path: from "place the electrons" to an algorithm that returns _every_ best Lewis structure of a closed-shell molecule.
The algorithm is the fixed-parameter tractable (FPT) one of Welsh and Allison (2019), below "W&A".
A claim is proved if the algorithm could give a wrong answer without it and it isn't obvious; the rest is only explained.

== Reading Plan

Optional, on paper, in this order. Stop anywhere.

+ *This note*, Parts I--III. The two lemmas in Part II carry everything after them.
+ *W&A*, pp. 2--3 ("Initialisation", "Electron assignment scoring") and pp. 5--7 ("Fixed parameter tractable"). The table below translates their notation. Skip local optimisation and A\*.
+ *This note*, Parts IV--V: all the optima, and formate worked by hand.

_A good place to stop. The rest adds other angles on the same idea._

4. *Böcker et al. (2011)*, the rest of §4.2 (pp. 1190--1191): the same dynamic program for a simpler score. Compare its three recurrences with @thm:recurrences. Skip §4.3, a variant with a different table.
+ *Cygan et al.*, §7.1--7.3.1: the textbook version, on a problem without chemistry (weighted independent set). Best if Part II or III feels shaky.
+ *Dehof et al. (2011)*: the same problem solved three ways, one of them FPT, with all optima enumerated.

*While reading, mark* any step where you can't say why it is true. Those are the places to start when you write your own version.

=== Notation, Against W&A

#table(
  columns: (auto, auto, 1fr),
  stroke: 0.4pt,
  inset: 5pt,
  table.header([*here*], [*W&A*], [*meaning*]),
  [$x(v)$, $x(e)$], [$c_p$], [pairs placed on an atom or bond; W&A count single electrons, and their $c_p [e]$ includes the first pair of the bond],
  [$p$], [$e_T slash 2$], [number of pairs to place, eq. 1],
  [$m(v)$, $m(e)$], [$m_v slash 2$, $m_e slash 2$], [most pairs that fit, eqs. 2--3],
  [$B_t$], [$V_t$], [atoms in the bag of node $t$],
  [$K_t$], [bag with bonds added], [_active_ positions: the atoms in the bag and all their bonds],
  [$X_t$], [$X_t$], [_forgotten_ positions],
  [$S_t [ell, k]$], [$S_t [l, k]$], [the table: best score of the forgotten positions],
)

Three places where W&A's text can trip you up:
- They call the table of a leaf "empty". It needs one entry: placing nothing costs nothing, $S[0, nothing] = 0$.
- They introduce and forget atoms and bonds one at a time. Here an atom moves together with its bonds, so there are fewer kinds of step to think about. The algorithm is the same.
- In eq. 19 (the root), the table on the right should be that of the _child_, $S_c$, not $S_r$.


// ============================================================================
#pagebreak()
== Part I: The Problem
// ============================================================================

_Goal:_ turn "find the best Lewis structure" into a minimization over whole numbers.

The input is a connected graph $G = (V, E)$ of atoms and bonds, hydrogens included, and a total charge $q$.
Atom $v$ has $nu_v$ valence electrons and $delta(v)$ bonds.
Every bond gets one electron pair to begin with; the question is where the remaining pairs go.

#definition(
  [
    A _placement_ $x$ puts $x(v) >= 0$ lone pairs on each atom $v$ and $x(e) >= 0$ extra pairs on each bond $e$.
    The atoms and bonds are together called _positions_.
    The bond order of $e$ and the formal charge of $v$ are
    $
    o(e) = 1 + x(e)
    quad quad
    F(v) = nu_v - 2 x(v) - sum_(e in.rev v) o(e)
    thick .
    $
  ],
  title: "Placement",
) <def:placement>

So a placement _is_ a Lewis structure: each atom owns its lone pairs and half of each bond.

#proposition(
  [
    The formal charges add up to $q$ if and only if the number of pairs placed is
    $
    p = 1/2 (sum_v nu_v - q) - abs(E)
    thick .
    $
  ],
  title: "Charge Fixes the Number of Pairs",
  proof: [
    Each bond has two ends, so it is counted twice in the sum over atoms:
    $
    sum_v F(v)
    = sum_v nu_v - 2 sum_v x(v) - 2 sum_e (1 + x(e))
    = sum_v nu_v - 2 abs(E) - 2 sum_"positions" x
    thick .
    $
    Set this equal to $q$ and solve for $sum x$.
  ],
) <prop:pairs>

This is the only _global_ condition in the problem: it ties together positions that are far apart.
Everything else is local.

An atom also has a limit on the pairs around it, $tau_v$ (1 for H, 4 for C, N, O; more for P and S with three or more bonds).
One pair per bond is already there, so an atom has room for $m(v) = tau_v - delta(v)$ more, and a bond $e = {u, v}$ for $m(e) = min(m(u), m(v))$.

#definition(
  [
    The score of a placement is
    $
    S(x) = sum_(v in V) f_v (x) + sum_(e in E) g_e (x(e))
    $
    where $f_v$ depends only on the element of $v$ and its formal charge $F(v)$, and $g_e$ only on the elements of $e$ and its order.
    If $v$ has more than $tau_v$ pairs around it, or the charge or order isn't in the score tables, the term is $infinity$.
    An _optimal_ placement has the lowest finite score among those with $p$ pairs.
  ],
  title: "Score",
) <def:score>

W&A take $f_v$ from computed energies of atoms and ions, and $g_e$ from bond dissociation energies.
The algorithm doesn't care where the numbers come from.
What it does use is the _shape_ of the score:

#align(center, block(width: 90%)[
  $f_v$ needs $x$ on $v$ _and on all bonds of $v$_, but nothing further away.
])

Trying every placement takes time exponential in the size of the molecule.
The rest of the note uses this locality to avoid that.


// ============================================================================
== Part II: Cutting a Molecule into Pieces
// ============================================================================

_Goal:_ find an order for working through the molecule in which only a few atoms matter at any time.

=== The Idea on a Tree

Suppose $G$ has no rings.
Pick a bond ${u, v}$ and cut it: the side of $u$ is a separate molecule, except that $f_u$ needs to know $x$ on the cut bond.
So for each value of $x$ on that bond, and each number of pairs $ell$ on that side, store the best score of that side.
The rest of the molecule needs _nothing else_ about it: not which atoms have the lone pairs, only the best score.
That is dynamic programming: many placements of a side share one entry $(ell, x)$, and only the best can be part of an optimum.

In a ring, cutting one bond separates nothing.
We have to cut at two places at once, and remember both.
A tree decomposition organizes such cuts.

=== Tree Decompositions

#definition(
  [
    A _tree decomposition_ of $G$ is a tree $T$ with a _bag_ $B_t subset.eq V$ for every node $t$, such that
    #enum(
      numbering: n => [(T#n)],
      [every atom is in some bag,],
      [for every bond ${u, v}$, some bag contains both $u$ and $v$,],
      [for every atom $v$, the nodes whose bags contain $v$ are _connected_ in $T$.],
    )
    Its _width_ is the size of its largest bag, minus 1.
  ],
  title: "Tree Decomposition",
) <def:tree-decomposition>

(T3) says that once we leave an atom behind while walking through $T$, we never meet it again.
A molecule without rings has a decomposition of width 1, and a single ring one of width 2 (@fig:ring).
Fused rings need a little more, but for typical molecules the width stays small however large the molecule is.

#figure(
  box(width: 330pt, height: 104pt, {
    set align(top + left)
    let c = (45pt, 52pt)
    let pts = range(6).map(i => (
      c.at(0) + 38pt * calc.sin(i * 60deg), c.at(1) - 38pt * calc.cos(i * 60deg),
    ))
    for i in range(6) { edge(pts.at(i), pts.at(calc.rem(i + 1, 6))) }
    for j in (1, 2, 3) { edge(pts.at(5), pts.at(j), stroke: (paint: rgb("#8b0000"), thickness: 0.7pt, dash: "dashed")) }
    for i in range(6) { vertex(..pts.at(i), [#(i + 1)]) }
    let y = 52pt
    edge((140pt, y), (308pt, y))
    for (i, (n, l)) in (([1 2 6], [eliminate 1]), ([2 3 6], [eliminate 2]), ([3 4 6], [eliminate 3]), ([4 5 6], [eliminate 4])).enumerate() {
      bag(140pt + 56pt * i, y, n, label: l)
    }
  }),
  caption: [
    A six-membered ring and a tree decomposition of width 2, made by eliminating atoms 1, 2, 3, 4 (@prop:elimination).
    The bags of 5 and 6 are contained in the last one, so they are left out.
    The dashed lines are the edges added on the way.
    Atom 6 is in every bag: it holds the ring open at one place while the other cut moves around.
  ],
) <fig:ring>

=== Making One

_Eliminating_ an atom means joining all its neighbours to each other, then deleting it.

#proposition(
  [
    Eliminate the atoms of $G$ in any order.
    For each atom $v$, let $B_v$ be $v$ together with its neighbours at the moment it is eliminated.
    Connect $B_v$ to $B_w$, where $w$ is the first of those neighbours to be eliminated later (if there are none, to any later bag).
    The result is a tree decomposition.
  ],
  title: "Elimination Gives a Tree Decomposition",
  proof: [
    Each bag except the last is connected to exactly one later bag, so $T$ is a tree.
    (T1): $v in B_v$.
    (T2): a bond is in the bag of whichever end is eliminated first.
    (T3): let $u in B_v$ with $u != v$. We show that the next bag, $B_w$, also contains $u$.
    Either $u = w$, or eliminating $v$ joined $u$ to $w$, so that $u$ is a neighbour of $w$ when $w$ is eliminated.
    Repeat: every bag containing $u$ is linked to $B_u$ through bags that contain $u$.
  ],
) <prop:elimination>

_Any_ order gives a correct decomposition; a bad one only gives larger bags, and a slower algorithm.
W&A always eliminate next the atom that adds the fewest new edges ("GreedyFillIn"), which works well for molecules.

=== Nice Tree Decompositions

Choose a root for $T$, so that every node has children _below_ it.
By adding intermediate bags, we can make every step a trivial one.

#definition(
  [
    A rooted tree decomposition is _nice_ if the root and the leaves have empty bags, and every other node $t$ (and the root) is one of
    - _introduce $v$_: one child $c$, with $B_t = B_c union {v}$ and $v in.not B_c$,
    - _forget $v$_: one child $c$, with $B_t = B_c without {v}$ and $v in B_c$,
    - _join_: two children $c$ and $d$, with $B_t = B_c = B_d$.
  ],
  title: "Nice Tree Decomposition",
) <def:nice>

The names describe what happens as we walk _inward_, from the leaves to the root, which is the direction of the calculation.
Walking _outward_ from the root, everything is reversed: an atom enters the bags where it is "forgotten", leaves them where it is "introduced", and the tree branches at a "join".

Computer scientists draw their trees upside down, with the root at the top and the leaves at the bottom (@fig:upside-down).
We follow them, so _below_ $t$ always means further out, _toward the leaves_, and the children of $t$ are the nodes just below it.

#figure(
  box(width: 400pt, height: 176pt, {
    set align(top + left)
    let rows = (
      (nothing, nothing, [forget $x$]),
      ($x$, $x$, [join]),
      ($x$, $x$, [forget $u$, $w$]),
      ($x u$, $x w$, [introduce $x$]),
      ($u$, $w$, [introduce $u$, $w$]),
      (nothing, nothing, [leaves]),
    )
    let arrow(x, from, to) = {
      let s = if to > from { -1 } else { 1 }
      edge((x, from), (x, to), stroke: 0.8pt)
      edge((x - 3pt, to + s * 5pt), (x, to), stroke: 0.8pt)
      edge((x + 3pt, to + s * 5pt), (x, to), stroke: 0.8pt)
    }
    let tree(x, y) = {
      let d = 30pt
      edge((x, y(0)), (x, y(1)))
      for s in (-1, 1) {
        edge((x, y(1)), (x + s * d, y(2)))
        edge((x + s * d, y(2)), (x + s * d, y(5)))
      }
      for (i, (l, r, _)) in rows.enumerate() {
        if i < 2 { bag(x, y(i), l, w: 32pt) } else {
          bag(x - d, y(i), l, w: 32pt)
          bag(x + d, y(i), r, w: 32pt)
        }
      }
    }
    let up(i) = 140pt - 26pt * i
    let down(i) = 10pt + 26pt * i
    let note(x, y, body, w: 80pt) = place(dx: x, dy: y - 5pt, box(width: w, text(size: 8pt, body)))
    tree(80pt, up)
    note(100pt, up(0), [root])
    arrow(18pt, up(5), up(0))
    tree(270pt, down)
    note(290pt, down(0), [root: forget $x$])
    note(290pt, down(1), [$t$: join])
    for i in range(2, 6) { note(322pt, down(i), rows.at(i).at(2)) }
    arrow(208pt, down(5), down(0))
    place(dx: 20pt, dy: 162pt, box(width: 120pt, align(center)[as trees grow]))
    place(dx: 200pt, dy: 162pt, box(width: 140pt, align(center)[as we draw them]))
  }),
  caption: [
    The same nice tree decomposition drawn both ways, for a chain of three atoms $u$--$x$--$w$.
    The arrows show the direction of the calculation, from the leaves to the root.
    At $t$, the atoms $u$ and $w$ have been forgotten, one in each branch; only $x$ is shared.
  ],
) <fig:upside-down>

To get a nice decomposition, replace each edge of $T$ by a path that first forgets the atoms that leave, then introduces those that arrive; split a node with several children into joins of identical bags; and extend the root and leaves to empty bags.
No bag gets larger than the ones we had.

#proposition(
  [
    Each atom is forgotten exactly once.
  ],
  title: "Forgotten Once",
  proof: [
    Walk outward from the root: we must show that each atom $v$ enters exactly once.
    The root bag is empty and some bag contains $v$ (T1), so $v$ enters at least once.
    Suppose it enters at two nodes, $c$ and $d$, named so that $d$ is not below $c$.
    The only way from $c$ to $d$ starts with the parent of $c$, whose bag does not contain $v$, since $v$ enters at $c$.
    So the nodes whose bags contain $v$ are not connected, which contradicts (T3).
  ],
) <prop:forgotten-once>

An atom can be introduced many times, though: once at the outer end of each branch that contains it.

The moment an atom is forgotten is the moment to score it.
The next two lemmas say that this is safe.

=== The Two Lemmas

For a node $t$, let $A_t$ be the atoms _forgotten_ at or below $t$: those in some bag below $t$, but not in $B_t$.

#figure(
  box(width: 300pt, height: 92pt, {
    set align(top + left)
    let (blue, red) = (rgb("#cfd3ee"), rgb("#e0a99c"))
    place(dx: 0pt, dy: 8pt, rect(width: 100pt, height: 60pt, radius: 8pt, fill: blue.lighten(50%), stroke: 0.6pt))
    place(dx: 118pt, dy: 8pt, rect(width: 64pt, height: 60pt, radius: 8pt, fill: red.lighten(50%), stroke: 0.6pt))
    place(dx: 200pt, dy: 8pt, rect(width: 100pt, height: 60pt, radius: 8pt, stroke: 0.6pt))
    edge((25pt, 38pt), (75pt, 22pt))
    edge((25pt, 38pt), (75pt, 54pt))
    let act = (thickness: 1.8pt, paint: rgb("#8b0000"))
    edge((75pt, 22pt), (150pt, 22pt), stroke: act)
    edge((75pt, 54pt), (150pt, 54pt), stroke: act)
    edge((150pt, 22pt), (150pt, 54pt), stroke: act)
    edge((150pt, 22pt), (225pt, 22pt), stroke: act)
    edge((150pt, 54pt), (225pt, 54pt), stroke: act)
    edge((225pt, 22pt), (275pt, 38pt))
    for p in ((25pt, 38pt), (75pt, 22pt), (75pt, 54pt)) { vertex(..p, [], fill: blue) }
    for p in ((150pt, 22pt), (150pt, 54pt)) { vertex(..p, [], fill: red) }
    for p in ((225pt, 22pt), (225pt, 54pt), (275pt, 38pt)) { vertex(..p, []) }
    place(dx: 0pt, dy: 74pt, box(width: 100pt, align(center)[forgotten, $A_t$]))
    place(dx: 118pt, dy: 74pt, box(width: 64pt, align(center)[bag, $B_t$]))
    place(dx: 200pt, dy: 74pt, box(width: 100pt, align(center)[not yet seen]))
  }),
  caption: [
    What a node $t$ sees.
    No bond goes directly from left to right (@lem:forgotten).
    The heavy bonds and the two atoms in the bag are the active positions $K_t$; the atoms and bonds on the left are the forgotten positions $X_t$.
  ],
) <fig:regions>

#lemma(
  [
    If $u in A_t$, then every neighbour of $u$ is in $A_t union B_t$.
  ],
  proof: [
    Some bag below $t$ contains $u$, but $B_t$ doesn't.
    The nodes whose bags contain $u$ are connected (T3), and a path from below $t$ to anywhere else goes through $t$, so _all_ of them are below $t$.
    Let $w$ be a neighbour of $u$.
    By (T2), some bag contains both, and it must be one of those below $t$.
    So $w$ occurs below $t$: it is in $B_t$, or it has been forgotten.
  ],
) <lem:forgotten>

#lemma(
  [
    Let $t$ be a join with children $c$ and $d$.
    Then $A_c$ and $A_d$ have no atom in common, and no bond connects them.
  ],
  title: "The Sides of a Join Are Independent",
  proof: [
    $A_c$ and $A_d$ contain the atoms forgotten in each branch.
    Each atom is forgotten only once (@prop:forgotten-once), so the two sets have no atom in common.
    An atom forgotten in one branch is only in bags of that branch, so no bag contains both an atom of $A_c$ and an atom of $A_d$.
    By (T2), no bond connects them.
  ],
) <lem:join>


// ============================================================================
== Part III: The Dynamic Program
// ============================================================================

_Goal:_ define the table stored at each node, and compute it from the tables below.

=== What to Remember

An atom's score needs all of its bonds, so we keep a bond active as long as _either_ end is in the bag.

#definition(
  [
    At a node $t$,
    - the _active_ positions $K_t$ are the atoms in $B_t$ and all bonds with at least one end in $B_t$;
    - the _forgotten_ positions $X_t$ are the atoms in $A_t$ and all bonds with both ends in $A_t$.
  ],
  title: "Active and Forgotten Positions",
) <def:active>

By @lem:forgotten, each bond of a forgotten atom is either active or forgotten.
So once we fix the placement $k$ on $K_t$, the score of everything in $X_t$ depends only on the placement inside $X_t$.

#definition(
  [
    For a number of pairs $ell$ and a placement $k$ on $K_t$, let $S_t [ell, k]$ be the lowest value of
    $
    sum_(v in A_t) f_v
    +
    sum_(e in X_t) g_e
    $
    over all placements on $X_t$ that use exactly $ell$ pairs, given $k$ on the active positions.
    It is $infinity$ if there are none.
  ],
  title: "Table",
) <def:table>

Each index has its job:
- $k$ is what the forgotten part shares with the rest: the bonds that cross over.
- $ell$ is there because of the one global condition (@prop:pairs). Without it, we couldn't tell at the end whether $p$ pairs had been used.
- The active positions are _not_ in the score yet. They are scored when they are forgotten, so nothing is counted twice.

=== The Recurrences

When $v$ is forgotten, the positions that go with it are $v$ itself and its bonds to atoms forgotten earlier:
$
R_v = {v} union { {u, v} in E | u in A_c }
thick .
$
Its bonds to atoms still in the bag stay active.

#theorem(
  [
    The tables satisfy the following, where $k|_(K_c)$ is $k$ restricted to $K_c$, and $abs(r)$ is the number of pairs in $r$.

    _Leaf._ $S_t [0, nothing] = 0$, and $S_t [ell, nothing] = infinity$ for $ell > 0$.

    _Introduce $v$._
    $
    S_t [ell, k] = S_c [ell, k|_(K_c)]
    $

    _Forget $v$._
    $
    S_t [ell, k]
    =
    min_(r "on" R_v)
    { S_c [ell - abs(r), k union r] + f_v (k union r) + sum_(e in R_v "a bond") g_e (r(e)) }
    $

    _Join._
    $
    S_t [ell, k]
    =
    min_(ell_c + ell_d = ell)
    { S_c [ell_c, k] + S_d [ell_d, k] }
    $

    At the root, $S_"root" [p, nothing]$ is the score of an optimal placement.
  ],
  title: "Recurrences",
  proof: [
    We check each kind of node against @def:table.

    _Leaf._ Nothing is forgotten, so the only placement is the empty one, with 0 pairs and score 0.

    _Introduce._
    First, $v$ was not forgotten below $c$: otherwise it would be in a bag below $c$ and in $B_t$, but not in $B_c$, against (T3).
    So $A_t = A_c$ and $X_t = X_c$: the sum is the same.
    The new active positions are $v$ and some of its bonds.
    None of these bonds goes to an atom in $A_c$, since by @lem:forgotten (at $c$) $v$ would then be in $A_c union B_c$.
    So the new positions don't affect the sum, and only $k|_(K_c)$ matters.

    _Forget._
    Now $A_t = A_c union {v}$ and $X_t = X_c union R_v$.
    All of $v$'s bonds are in $K_c$, so $K_c = K_t union R_v$.
    A placement on $X_t$ with $ell$ pairs is therefore a placement $r$ on $R_v$ together with one on $X_c$ with $ell - abs(r)$ pairs.
    The sum for $t$ is the sum for $c$, plus the terms of $v$ and of the bonds in $R_v$.
    These extra terms depend only on $k union r$.
    So for each $r$, the best choice on $X_c$ is $S_c [ell - abs(r), k union r]$, and we take the best $r$.

    _Join._
    By @lem:join, $X_t$ is the union of $X_c$ and $X_d$, with nothing in common and no bond left over between them.
    A placement on $X_t$ is one on each, their pairs add up to $ell$, and the sum is the sum of the two.
    With $k$ fixed, neither side affects the other, so each can be minimized separately.

    _Root._ The bag is empty, so every position is forgotten, and @def:table is the definition of an optimal placement (@def:score).
  ],
) <thm:recurrences>

So the algorithm is:

#rect(width: 100%, inset: 8pt)[
  #set text(size: 10pt)
  *Algorithm.* All optimal Lewis structures of $(G, q)$.
  + Compute $p$ (@prop:pairs) and the room $m$ at each position.
  + Eliminate atoms, fewest new edges first, to get a tree decomposition; make it nice.
  + From the leaves to the root, fill in $S_t$ by @thm:recurrences. In each entry, also store _every_ choice that attains the minimum.
  + From $S_"root" [p, nothing]$, follow the stored choices back down (Part IV).
]

#remark(
  [
    An entry needs a value of $ell <= p$ and a placement on $K_t$.
    Atoms have few bonds and each position has room for few pairs, so the number of placements $k$ is bounded in terms of the width alone.
    The work is then that bound, times a polynomial in the size of the molecule: this is what _fixed-parameter tractable_ means, with the width as the parameter.
    W&A's eqs. 11--13 narrow the range of $ell$, which saves time but changes nothing else.
  ],
  title: "Cost",
) <rem:cost>

#remark(
  [
    Böcker et al. score an atom by its total valence, without lone pairs or a total charge.
    So they need no $ell$, and their table is indexed by the orders of the bonds _inside_ the bag and, for each atom in the bag, how much valence its bonds to forgotten atoms have used.
    At a join these amounts add up, whereas here the two sides have to agree on $k$.
    The reasoning is the same: score an atom when it is forgotten.
  ],
  title: "Comparison with Böcker",
) <rem:bocker>


// ============================================================================
== Part IV: Every Optimum
// ============================================================================

_Goal:_ get all the best Lewis structures, not just the best score.

Resonance structures are often exact ties, so returning just one would be an arbitrary choice.
In each table entry, store all choices that attain the minimum: the $r$'s at a forget node, the splits $(ell_c, ell_d)$ at a join.
To trace back, start at the root entry and make one stored choice at every node on the way down.
The $r$'s picked up along the way form a placement, since each position is in exactly one $R_v$.

#proposition(
  [
    Tracing back in all possible ways gives every optimal placement, each exactly once.
  ],
  title: "Trace Back",
  proof: [
    We show, from the leaves up, that tracing back from any finite entry $S_t [ell, k]$ gives every placement on $X_t$ that attains it, once each.
    Leaves have only the empty placement, and at an introduce node nothing changes.

    _Forget._
    A placement $y$ on $X_t$ is a pair $(r, y')$, with $r$ its part on $R_v$ and $y'$ its part on $X_c$.
    Its sum equals the minimum exactly when $r$ is a stored choice _and_ $y'$ attains $S_c [ell - abs(r), k union r]$: if either failed, the sum would be higher.
    So all of them are found.
    None is found twice, because $y$ determines $r$.

    _Join._
    The same, with $y = (y_c, y_d)$.
    Here $y$ determines the split, since $ell_c$ is the number of pairs it puts on $X_c$.
  ],
) <prop:trace-back>

"Once each" is worth having: no duplicates to remove afterwards.
Two practical points for the implementation:
- Ties must be _exact_. With rounded decimals, two equal sums can differ in the last digit, so use integer scores, as W&A's code does.
- Different placements can still be the same structure up to symmetry, like the two of formate below. The algorithm works with labelled atoms and returns both.

#remark(
  [
    The assumption of a closed shell enters in two places: electrons come in _pairs_, and $f_v$ knows only the charge of an atom, not its number of unpaired electrons.
    A version for radicals would have to change both, for example by also placing single electrons and carrying their number along, as $ell$ does for pairs.
    Lemmas 1 and 2 are about the graph alone, so they would still hold.
    How to _score_ a radical site is the open question.
  ],
  title: "Where Radicals Would Enter",
) <rem:radicals>


// ============================================================================
#pagebreak()
== Part V: Formate by Hand
// ============================================================================

_Goal:_ run the whole algorithm once on HCO#sub[2]#super[−].

Call the atoms H, C, O#sub[1], O#sub[2], and the C--O bonds 1 and 2.

*Pairs to place.* $p = 1/2 (1 + 4 + 6 + 6 + 1) - 3 = 6$.

*Room.* $m("H") = 0$, $m("C") = 4 - 3 = 1$, $m("O") = 4 - 1 = 3$.
The C--O bonds have room for $min(1, 3) = 1$ and the C--H bond for 0.

*Scores.* These are the numbers in W&A's code (def2-SVPD, integer units).
H and the C--H bond always contribute the same amount, $51069 + 33665$, so we leave them out.

#align(center, table(
  columns: 5,
  stroke: 0.4pt,
  align: (left, right, right, right, right),
  table.header([*atom*], [$F = -1$], [$F = 0$], [$F = +1$], [$F = +2$]),
  [C], [43392], [45131], [86017], [175176],
  [O], [38101], [42660], [91216], [219639],
))
#align(center)[C--O single: 35871 #h(2em) C=O double: 23162]

*Decomposition.* Eliminate H, O#sub[1], O#sub[2], C. Each atom around C gets its own branch, and they meet at the bag ${"C"}$.

#figure(
  box(width: 370pt, height: 112pt, {
    set align(top + left)
    let xs = (20pt, 78pt, 140pt, 202pt)
    let b(x, y, n, l) = bag(x, y, text(size: 9pt, n), label: l, w: 34pt)
    let (y1, y2, y3) = (24pt, 60pt, 96pt)
    for y in (y1, y2, y3) { edge((xs.at(0), y), (xs.at(3), y)) }
    edge((xs.at(3), y1), (258pt, 42pt))
    edge((xs.at(3), y2), (258pt, 42pt))
    edge((258pt, 42pt), (306pt, 60pt))
    edge((xs.at(3), y3), (306pt, 60pt))
    edge((306pt, 60pt), (352pt, 60pt))
    for (y, n) in ((y1, [O#sub[1]]), (y2, [O#sub[2]]), (y3, [H])) {
      b(xs.at(0), y, $nothing$, [leaf])
      b(xs.at(1), y, n, [introduce])
      b(xs.at(2), y, [#n C], [introduce C])
      b(xs.at(3), y, [C], [forget])
    }
    b(258pt, 42pt, [C], [join])
    b(306pt, 60pt, [C], [join])
    b(352pt, 60pt, $nothing$, [forget C])
  }),
  caption: [A nice tree decomposition of formate, with the root on the right.],
) <fig:formate>

*Forget O#sub[1].*
The bond to C stays active, so $R = {"O"_1}$, and the entries depend on $ell$ (the lone pairs on O#sub[1]) and on $x_1$, the extra pairs on bond 1.
The charge is $F = 6 - 2 ell - (1 + x_1)$.

#align(center, table(
  columns: 4,
  stroke: 0.4pt,
  align: (left, right, right, right),
  table.header([$S[ell, x_1]$], [$ell = 1$], [$ell = 2$], [$ell = 3$]),
  [$x_1 = 0$], [$F = +3$: large], [$F = +1$: 91216], [$F = -1$: *38101*],
  [$x_1 = 1$], [$F = +2$: 219639], [$F = 0$: *42660*], [too many pairs: $infinity$],
))

O#sub[2] has the same table. The H branch has the single entry $ell = 0$, which we left out.

*Join.*
The active positions are C and its bonds, with $k = (x_"C", x_1, x_2)$.
There is room for only one extra pair around C, so $k$ has four possible values, and the last step needs $ell = 6 - abs(k)$.

#align(center, table(
  columns: 4,
  stroke: 0.4pt,
  align: (left, center, left, right),
  table.header([$k = (x_"C", x_1, x_2)$], [$ell$], [split over O#sub[1] and O#sub[2]], [$S[ell, k]$]),
  [$(0, 0, 0)$], [6], [$3 + 3$], [76202],
  [$(1, 0, 0)$], [5], [$3 + 2$ and $2 + 3$ (tied)], [129317],
  [$(0, 1, 0)$], [5], [$2 + 3$], [80761],
  [$(0, 0, 1)$], [5], [$3 + 2$], [80761],
))

*Forget C.*
All that is left goes with C, so add its score and those of both bonds.

#align(center, table(
  columns: 4,
  stroke: 0.4pt,
  align: (left, right, left, right),
  table.header([$r$], [$F("C")$], [added], [total]),
  [$(0, 0, 0)$], [$+1$], [$86017 + 35871 + 35871$], [233961],
  [$(1, 0, 0)$], [$-1$], [$43392 + 35871 + 35871$], [244451],
  [$(0, 1, 0)$], [$0$], [$45131 + 23162 + 35871$], [*184925*],
  [$(0, 0, 1)$], [$0$], [$45131 + 35871 + 23162$], [*184925*],
))

*Trace back.*
Two choices are tied at the root.
The first, $(0, 1, 0)$, leads to the split $2 + 3$: bond 1 is double, O#sub[1] has two lone pairs, and O#sub[2] has three and the charge $-1$.
The second is its mirror image.
These are the two resonance structures of formate, each found once.

#remark(
  [
    Do CO#sub[2] with the same scores.
    Check first that $p = 6$ again, and that C now has room for two pairs.
    There is no entry for a C--O triple bond, so its score is $infinity$.
    You should find a single optimum, with total score 176775.
  ],
  title: "To Try",
) <rem:exercise>
