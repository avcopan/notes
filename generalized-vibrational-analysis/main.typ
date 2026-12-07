#import "/lib.typ": *
#show: note


= Generalized Vibrational Analysis


// ============================================================================
== Part I: Linear Algebra on a Metric Space
// ============================================================================

_Goal:_ establish vectors, covectors, the metric, and projection operators within a general metric space.

#definition(
  [
    Let $V$ be an $n$-dimensional real vector space with basis ${bold(e)_i}$.
    Every vector $bold(v) in V$ has components $v^i$ with $bold(v) = v^i bold(e)_i$,
    where repeated upper and lower indices are summed.
    A _covector_ is a linear map $bold(alpha): V -> RR$,
    and the covectors form the _dual space_ $V^*$.
    The components of a covector are $alpha_i equiv bold(alpha)(bold(e)_i)$,
    so that $bold(alpha)(bold(v)) = alpha_i v^i$.
  ],
  title: "Vectors and covectors",
) <def:vectors-and-covectors>

#definition(
  [
    A _metric_ on $V$ is a symmetric, positive-definite bilinear form $physica.iprod(dot, dot): V times V -> RR$.
    Its components are $G_(i j) equiv physica.iprod(bold(e)_i, bold(e)_j) = G_(j i)$,
    so that
    $
    physica.iprod(bold(v), bold(w)) = G_(i j) v^i w^j.
    $
  ],
  title: "Metric",
) <def:metric>

#definition(
  [
    The _lowering_ ("flat") of a vector $bold(v)$ is the covector
    $bold(v)^flat equiv physica.iprod(bold(v), dot)$,
    i.e. $bold(v)^flat (bold(w)) = physica.iprod(bold(v), bold(w))$.
    The components of a lowered vector are therefore given by
    $v_i
    equiv (bold(v)^flat)_i = G_(i j) v^j
    $,
    where the covariant metric $G_(i j)$ acts as the transformation matrix of the lowering operation, $flat: V -> V^*$.
    Note that
    $
    physica.iprod(bold(v), bold(w)) = G_(i j) v^i w^j = v_i w^i thin ,
    $
    i.e. the contraction of one vector with the lowered version of another is equal to their inner product.
  ],
  title: "Lowering",
  proof: [
    By @def:vectors-and-covectors and @def:metric,
    $v_i = bold(v)^flat (bold(e)_i) = physica.iprod(bold(v), bold(e)_i) = G_(j i) v^j = G_(i j) v^j$
    and $physica.iprod(bold(v), bold(w)) = bold(v)^flat (bold(w)) = v_i w^i$.
  ],
) <def:lowering>

#proposition(
  [
    The lowering operation, $flat: V -> V^*$, is a linear and invertible mapping.
  ],
  title: "Lowering is invertible",
  proof: [
    Linearity follows from bilinearity of the inner product:
    given an arbitrary linear combination,
    $bold(v) = c^I bold(v)_I$,
    the inner product satisfies
    $physica.iprod(bold(v), bold(w)) = c^I physica.iprod(bold(v)_I, bold(w))$,
    which implies $bold(v)^flat = c^I bold(v)_I^flat$.
    To prove invertibility, first note that _only_ the zero vector maps to the zero-covector:
    $bold(v)^flat = bold(0)
    arrow.double physica.iprod(bold(v), bold(v)) = bold(v)^flat (bold(v)) = 0
    arrow.double bold(v) = bold(0)$.
    It therefore follows that the mapping is one-to-one:
    $bold(v)^flat = bold(w)^flat
    arrow.double bold(v)^flat - bold(w)^flat = (bold(v) - bold(w))^flat = bold(0)
    arrow.double bold(v) - bold(w) = bold(0)
    arrow.double bold(v) = bold(w)
    $.
    This proves the result, because a one-to-one linear mapping between spaces of equal dimension is automatically invertible.
  ],
) <prop:lowering-is-invertible>

#definition(
  [
    The _raising_ (sharp) map $sharp: V^* -> V$ is the inverse of $flat$.
    Given a vector $bold(v)$ which maps to a covector $bold(alpha) equiv bold(v)^flat$ upon lowering,
    raising maps the covector image $bold(alpha)$ back to the original vector, $bold(alpha)^sharp = bold(v)$.
    Since these mappings are inverses of each other,
    $(bold(v)^flat)^sharp = bold(v)$ and $(bold(alpha)^sharp)^flat = bold(alpha)$.
    The components of a raised covector are given by
    $alpha^i equiv (bold(alpha)^sharp)^i = G^(i j) alpha_j$,
    where the transformation matrix for raising, $G^(i j)$,
    must be the inverse of the transformation matrix for lowering, $G_(i j)$,
    since $sharp$ is the inverse of $flat$:#footnote[
      _Exercise:_
      Show this by translating 
      $bold(alpha) = bold(v)^flat$
      and
      $bold(v) = bold(alpha)^sharp$
      into components and substituting one into the other.
    ]
    $
      G^(i k) G_(k j) = G_(j k) G^(k i) = delta^i_j thin .
    $
    As the inverse of a symmetric positive-definite matrix, $G^(i j)$ is also symmetric and positive-definite and thus also a valid metric.
    This _contravariant metric_ serves as a metric for the dual space $V^*$, where the inner product of covectors can be defined as
    $
    physica.iprod(bold(beta), bold(alpha))
    equiv G^(i j) beta_i alpha_j
    = beta_i alpha^i thin .
    $
    Note that the two inner products are consistent with each other:
    $physica.iprod(bold(v), bold(w))
    = physica.iprod(bold(v)^flat, bold(w)^flat)
    $
    and
    $physica.iprod(bold(beta), bold(alpha))
    = physica.iprod(bold(beta)^sharp, bold(alpha)^sharp)$.#footnote[
      _Exercise:_ Verify this.
    ]
  ],
  title: "Raising",
) <def:raising>


=== Projection

#definition(
  [
    An _orthogonal projector_ is a linear map $bold(P): V -> V$,
    with components $(bold(P) bold(v))^i = P^i_j v^j$,
    that is idempotent and self-adjoint:
    $
    bold(P)^2 = bold(P)
    quad quad
    physica.iprod(bold(P) bold(v), bold(w)) = physica.iprod(bold(v), bold(P) bold(w)).
    $
    Its _complement_ is $bold(Q) = bold(1) - bold(P)$.
  ],
  title: "Orthogonal projector",
) <def:orthogonal-projector>

#theorem(
  [
    For $bold(v) != bold(0)$, the orthogonal projector onto $"span"{bold(v)} subset V$ is given by
    $
    bold(P)_bold(v)
    = frac(bold(v) times.o bold(v)^flat, physica.iprod(bold(v), bold(v)))
    quad arrow.double.l.r quad
    (bold(P)_bold(v))^i_j = frac(v^i v_j, physica.iprod(bold(v), bold(v)))
    $
    and $bold(Q)_bold(v) = bold(1) - bold(P)_bold(v)$ is the orthogonal projector onto the orthogonal complement of $bold(v)$.
  ],
  title: "Projection onto a vector",
  proof: [
    The equivalence of expressions follows from @def:lowering.
    Note that $hfrac(bold(v), physica.iprod(bold(v), bold(v))) = bold(e)_bold(v)$
    is a unit vector in the direction of $bold(v)$.
    Therefore,
    $bold(P)_bold(v) bold(w)
    = frac(bold(v), physica.iprod(bold(v), bold(v))) physica.iprod(bold(v), bold(w))
    = bold(e)_bold(v) physica.iprod(bold(v), bold(w))
    = bold(w)_parallel
    $
    is the component of $bold(w)$ parallel to $bold(v)$.
    Therefore,
    $bold(Q)_bold(v) bold(w)
    = bold(w) - bold(w)_parallel
    = bold(w)_perp
    $
    is the component of $bold(w)$ orthogonal to $bold(v)$.
    So, these transformations do indeed map onto $"span"{bold(v)}$ and its orthogonal complement,
    respectively.
    Idempotency follows from
    $bold(P)_bold(v)^2 bold(w)
    = bold(P)_bold(v) bold(w)_parallel = bold(w)_parallel = bold(P)_bold(v) bold(w)$
    and
    $bold(Q)_bold(v)^2 bold(w)
    = bold(Q)_bold(v) bold(w)_perp = bold(w)_perp = bold(Q)_bold(v) bold(w)$.
    Self-adjointness follows from
    $physica.iprod(bold(P)_bold(v) bold(w), bold(u))
    = frac(
      physica.iprod(bold(v), bold(w)) physica.iprod(bold(v), bold(u)),
      physica.iprod(bold(v), bold(v))
    )
    = physica.iprod(bold(w), bold(P)_bold(v) bold(u))
    $.
  ],
) <thm:projection-onto-a-vector>

#corollary(
  [
    For $bold(alpha) != bold(0)$,
    the orthogonal projector onto $"span"{bold(alpha)^sharp} subset V$ is given by
    $
      bold(P)_(bold(alpha))
      = frac(bold(alpha)^sharp times.o bold(alpha), physica.iprod(bold(alpha), bold(alpha)))
      quad arrow.double.l.r quad
      (bold(P)_bold(alpha))^i_j = frac(alpha^i alpha_j, physica.iprod(bold(alpha), bold(alpha)))
    $
    and $bold(Q)_bold(alpha) = bold(1) - bold(P)_bold(alpha)$ is the orthogonal projector onto the orthogonal complement of $bold(alpha)^sharp$.
  ],
  title: "Projection onto a covector",
  proof: [
    This follows by substituting $bold(v) = bold(alpha)^sharp$ into @thm:projection-onto-a-vector.
  ],
) <cor:projection-of-covectors>

#definition(
  [
    A linear map $bold(P): V -> V$ also acts _to the left_ on covectors,
    $bold(beta) bold(P) equiv bold(beta) compose bold(P)$, with components
    $(bold(beta) bold(P))_j = beta_i P^i_j$.
    For an orthogonal projector, self-adjointness means that $bold(P)$ commutes with lowering and raising:
    $
    (bold(P) bold(v))^flat = bold(v)^flat bold(P)
    quad quad
    (bold(beta) bold(P))^sharp = bold(P) bold(beta)^sharp
    quad arrow.double.l.r quad
    G_(i k) P^k_j = P^k_i G_(k j).
    $
    Acting to the left, $bold(P)$ is therefore an orthogonal projector on $V^*$,
    with respect to the covector inner product, onto the lowered image of its range.
    In particular,
    $
    bold(beta) bold(P)_bold(alpha)
    = frac(physica.iprod(bold(beta), bold(alpha)), physica.iprod(bold(alpha), bold(alpha))) bold(alpha)
    $
    is the component of $bold(beta)$ parallel to $bold(alpha)$,
    and $bold(beta) bold(Q)_bold(alpha)$ is the component orthogonal to it.
  ],
  title: "Projectors acting to the left",
  proof: [
    For any $bold(w)$,
    $(bold(P) bold(v))^flat (bold(w))
    = physica.iprod(bold(P) bold(v), bold(w))
    = physica.iprod(bold(v), bold(P) bold(w))
    = bold(v)^flat (bold(P) bold(w))
    = (bold(v)^flat bold(P))(bold(w))$.
    Setting $bold(v) = bold(beta)^sharp$ and raising both sides gives the second relation.
    The rest follows because $flat$ and $sharp$ carry idempotency and self-adjointness between $V$ and $V^*$
    (@def:raising), and because $bold(beta) bold(P)_bold(alpha) = (bold(P)_bold(alpha) bold(beta)^sharp)^flat$
    (@cor:projection-of-covectors).
  ],
) <def:projector-acting-left>

#definition(
  [
    The projection of a bilinear form $H_(i j)$ by an orthogonal projector $bold(P)$ is
    $H(bold(P) bold(v), bold(P) bold(w))$, with components
    $
    (H^bold(P))_(i j) equiv P^k_i H_(k l) P^l_j.
    $
  ],
  title: "Projection of a bilinear form",
) <def:projection-of-a-bilinear-form>


// ============================================================================
#pagebreak()
== Part II: Coordinates and Derivatives
// ============================================================================

_Goal:_ show that coordinate displacements are vectors and derivatives are covectors,
so that the machinery of Part I applies to them,
and show how a metric on one set of coordinates carries over to another.

#definition(
  [
    Let $q^mu$ be coordinates on a neighborhood of a reference point in configuration space.
    Infinitesimal displacements $dif bold(q)$, with components $dif q^mu$, are vectors.
    For a smooth function $f$, the differential
    $dif f (dif bold(q)) = physica.pdv(f, q^mu) dif q^mu$
    is linear in $dif bold(q)$,
    so $dif f$ is a covector with components $physica.pdv(f, q^mu)$.
  ],
  title: "Displacements and differentials",
) <def:displacements-and-differentials>

#definition(
  [
    A second set of $m <= n$ coordinates $q^i = q^i (q^mu)$ has _Jacobian_ and _second derivative_
    $
    B^i_mu equiv physica.pdv(q^i, q^mu)
    quad quad
    C^i_(mu nu) equiv physica.pdv(q^i, q^mu, q^nu) = C^i_(nu mu).
    $
    Greek indices $mu, nu, rho, sigma$ label the original coordinates and Latin indices $i, j, k, l$ label the new ones.
    We write $V$ and $W$ for the spaces of displacements $dif q^mu$ and $dif q^i$.
    We assume $B^i_mu$ has full row rank at the reference point, so that $bold(B): V -> W$ is surjective.
  ],
  title: "Coordinate map",
) <def:coordinate-map>

#proposition(
  [
    $
    dif q^i = B^i_mu dif q^mu
    $
  ],
  title: "Displacements push forward",
  proof: [
      This is the chain rule applied to $q^i (q^mu)$:
      to first order, $dif q^i = physica.pdv(q^i, q^mu) dif q^mu$.
  ],
) <prop:displacements-push-forward>

#proposition(
  [
    If $f$ depends on $q^mu$ only through $q^i$, then
    $
    physica.pdv(f, q^mu) = physica.pdv(f, q^i) B^i_mu,
    $
    i.e. $dif f$ in the $q^mu$ coordinates is $dif f$ in the $q^i$ coordinates acting to the left on $bold(B)$
    (cf. @def:projector-acting-left).
    More generally, $bold(B)$ _pulls back_ any covector $bold(beta) in W^*$ to
    $bold(beta) bold(B) equiv bold(beta) compose bold(B) in V^*$, with components $beta_i B^i_mu$,
    and $bold(beta) bold(B) = bold(0)$ only if $bold(beta) = bold(0)$.
  ],
  title: "Gradients pull back",
  proof: [
      This is the chain rule applied to $f(q^i (q^mu))$.
      If $bold(beta) bold(B) = bold(0)$, then $bold(beta)(bold(B) bold(v)) = 0$ for all $bold(v) in V$,
      and since $bold(B)$ is surjective, every $bold(w) in W$ is some $bold(B) bold(v)$, so $bold(beta) = bold(0)$.
  ],
) <prop:gradients-pull-back>

#remark(
  [
    When $m = n$ and $bold(B)$ is invertible, these become the classical contravariant and covariant transformation laws,
    and the contraction $physica.pdv(f, q^i) dif q^i = physica.pdv(f, q^mu) dif q^mu$ is invariant.
    When $m < n$, displacements can only be pushed forward and gradients can only be pulled back.
  ],
  title: "Transformation laws",
) <rem:transformation-laws>

#proposition(
  [
    If $f$ depends on $q^mu$ only through $q^i$, then
    $
    physica.pdv(f, q^mu, q^nu)
    = physica.pdv(f, q^i, q^j) B^i_mu B^j_nu
    + physica.pdv(f, q^k) C^k_(mu nu).
    $
    Second derivatives therefore transform as a bilinear form only when the map is linear ($C = 0$)
    or at a stationary point ($partial f slash partial q^k = 0$).
  ],
  title: "Second derivatives",
  proof: [
      Differentiate @prop:gradients-pull-back with respect to $q^nu$, using the product rule and the chain rule:
      $physica.pdv(f, q^mu, q^nu)
      = physica.pdv(f, q^i, q^j) B^j_nu B^i_mu
      + physica.pdv(f, q^k) physica.pdv(B^k_mu, q^nu)$,
      where $partial B^k_mu slash partial q^nu = C^k_(mu nu)$.
  ],
) <prop:second-derivatives>


=== Metrics in new coordinates

Suppose now that the displacements $dif q^mu$ carry a metric $G_(mu nu)$.

#definition(
  [
    The _induced metric_ on $W$ is the one under which covectors, such as gradients,
    keep their inner product when pulled back:
    $physica.iprod(bold(beta), bold(gamma))_W equiv physica.iprod(bold(beta) bold(B), bold(gamma) bold(B))_V$, i.e.
    $
    G^(i j) equiv B^i_mu B^j_nu G^(mu nu),
    $
    with covariant metric $G_(i j)$ given by its inverse.
  ],
  title: "Induced metric",
  proof: [
    $G^(i j)$ is symmetric because $G^(mu nu)$ is, and it is positive-definite because
    $G^(i j) beta_i beta_j = physica.iprod(bold(beta) bold(B), bold(beta) bold(B))_V > 0$ for $bold(beta) != bold(0)$,
    since then $bold(beta) bold(B) != bold(0)$ (@prop:gradients-pull-back).
    It is therefore a valid metric on $W^*$, and its inverse is a metric on $W$ (@def:raising).
  ],
) <def:induced-metric>

#theorem(
  [
    Let $W$ carry the metric induced by $bold(B)$, and define the _lift_ $bold(A): W -> V$ by
    $bold(A) bold(w) equiv ((bold(w)^flat) bold(B))^sharp$, i.e.
    $
    A^mu_i = G^(mu nu) B^k_nu G_(k i).
    $
    Then:
    (a) $bold(B) bold(A) = bold(1)_W$;
    (b) $bold(A) bold(B)$ is the orthogonal projector onto $(ker bold(B))^perp$,
    and $bold(A)$ maps $W$ one-to-one onto $(ker bold(B))^perp$;
    (c) $physica.iprod(bold(A) bold(w), bold(A) bold(w)')_V = physica.iprod(bold(w), bold(w)')_W$.
    When $m = n$, $bold(A) = bold(B)^(-1)$.
  ],
  title: "Lift",
  proof: [
      First, for any $bold(v), bold(u) in V$,
      $physica.iprod(bold(A) bold(B) bold(v), bold(u))_V
      = G_(mu rho) G^(mu nu) B^k_nu G_(k i) B^i_sigma v^sigma u^rho
      = G_(k i) (bold(B) bold(u))^k (bold(B) bold(v))^i
      = physica.iprod(bold(B) bold(v), bold(B) bold(u))_W$. $(dagger)$
      (a) $B^i_mu A^mu_j = B^i_mu B^k_nu G^(mu nu) G_(k j) = G^(i k) G_(k j) = delta^i_j$ by @def:induced-metric.
      (b) Let $bold(P) = bold(A) bold(B)$.
      By (a), $bold(P)^2 = bold(A) (bold(B) bold(A)) bold(B) = bold(P)$, and by $(dagger)$, $bold(P)$ is self-adjoint.
      Also by (a), $bold(B) bold(P) = bold(B)$, so $bold(P) bold(v) = bold(0)$ if and only if $bold(B) bold(v) = bold(0)$, i.e. $ker bold(P) = ker bold(B)$.
      The range of a self-adjoint projector is the orthogonal complement of its kernel
      (if $bold(P) bold(u) = bold(0)$, then $physica.iprod(bold(P) bold(v), bold(u)) = physica.iprod(bold(v), bold(P) bold(u)) = 0$, and the dimensions add to $n$).
      By (a), $bold(A)$ is one-to-one, and since $bold(A) = bold(P) bold(A)$ and $bold(P) = bold(A) bold(B)$,
      its range is the range of $bold(P)$.
      (c) By (a) and $(dagger)$,
      $physica.iprod(bold(A) bold(w), bold(A) bold(w)')_V
      = physica.iprod(bold(A) bold(B) bold(A) bold(w), bold(A) bold(w)')_V
      = physica.iprod(bold(B) bold(A) bold(w), bold(B) bold(A) bold(w)')_W
      = physica.iprod(bold(w), bold(w)')_W$.
      When $m = n$, (a) makes $bold(A)$ the inverse of $bold(B)$.
  ],
) <thm:lift>


// ============================================================================
#pagebreak()
== Part III: The Physical Model
// ============================================================================

_Goal:_ identify the kinetic energy as the metric, and apply Part I to Cartesian, mass-weighted Cartesian, and internal coordinates.

#definition(
  [
    For $N$ atoms with Cartesian coordinates $x^mu$ ($mu = 1, dots, 3N$),
    let $m_((mu))$ denote the mass of the atom to which coordinate $mu$ belongs.
    Cartesian displacements from a reference geometry are $q^mu = x^mu - x^mu_0$.
    The _kinetic-energy metric_ is
    $
    G_(mu nu) equiv m_((mu)) delta_(mu nu),
    $
    chosen so that $T = 1/2 physica.iprod(dot(bold(q)), dot(bold(q)))$.
  ],
  title: "Cartesian coordinates and kinetic-energy metric",
) <def:kinetic-energy-metric>

#proposition(
  [
    $
    G^(mu nu) = m_((mu))^(-1) delta^(mu nu)
    $
  ],
  title: "Contravariant Cartesian metric",
  proof: [
      By @def:raising, $G^(mu nu)$ is the inverse of the diagonal matrix $m_((mu)) delta_(mu nu)$.
  ],
) <prop:contravariant-cartesian-metric>

#definition(
  [
    The mass-weighted Cartesian displacements are $tilde(q)^mu equiv m_((mu))^(1/2) q^mu$.
    Mass-weighted quantities are marked with a tilde.
  ],
  title: "Mass-weighted coordinates",
) <def:mass-weighted-coordinates>

#proposition(
  [
    $
    tilde(G)_(mu nu) = delta_(mu nu)
    quad quad
    tilde(G)^(mu nu) = delta^(mu nu)
    $
  ],
  title: "Mass-weighted metric",
  proof: [
      The map $q^mu -> tilde(q)^mu$ is linear and invertible, with Jacobian $m_((mu))^(1/2) delta^mu_nu$.
      For an invertible map, the induced metric is the same inner product expressed in the new components
      (@thm:lift (c) with $bold(A) = bold(B)^(-1)$),
      so @def:induced-metric and @prop:contravariant-cartesian-metric give
      $tilde(G)^(mu nu) = m_((mu))^(1/2) m_((nu))^(1/2) m_((mu))^(-1) delta^(mu nu) = delta^(mu nu)$,
      whose inverse is $tilde(G)_(mu nu) = delta_(mu nu)$.
      As a check, $T = 1/2 sum_mu m_((mu)) (dot(q)^mu)^2 = 1/2 sum_mu (dot(tilde(q))^mu)^2$.
  ],
) <prop:mass-weighted-metric>

#definition(
  [
    Internal coordinates $q^i$ ($i = 1, dots, M$, with $M = 3N - 6$, or $3N - 5$ for linear molecules)
    are displacements of non-redundant functions of the geometry that are invariant to overall translation and rotation.
    Their mass-weighted Jacobian (B-matrix) and its derivative (C-tensor) are
    $
    tilde(B)^i_mu equiv physica.pdv(q^i, tilde(q)^mu)
    quad quad
    tilde(C)^i_(mu nu) equiv physica.pdv(q^i, tilde(q)^mu, tilde(q)^nu),
    $
    and $tilde(B)^i_mu$ has full row rank at the reference geometry.
    Index-free internal-coordinate objects are marked with a prime, e.g. $bold(v)'$.
  ],
  title: "Internal coordinates",
) <def:internal-coordinates>

#theorem(
  [
    The metric induced on internal coordinates by $tilde(bold(B))$ has contravariant components
    $
    G^(i j) = delta^(mu nu) tilde(B)^i_mu tilde(B)^j_nu = sum_mu m_((mu))^(-1) B^i_mu B^j_mu,
    $
    where $B^i_mu = partial q^i slash partial q^mu$.
    The covariant internal-coordinate metric $G_(i j)$ is its inverse.
  ],
  title: "Wilson G-matrix",
  proof: [
      By @prop:displacements-push-forward, displacements map as $dif q^i = tilde(B)^i_mu dif tilde(q)^mu$,
      and $tilde(bold(B))$ is surjective (@def:internal-coordinates).
      @def:induced-metric with $B^i_mu = tilde(B)^i_mu$ and @prop:mass-weighted-metric give the first form.
      For the second, $q^nu = m_((nu))^(-1/2) tilde(q)^nu$ and @prop:gradients-pull-back give
      $tilde(B)^i_mu = m_((mu))^(-1/2) B^i_mu$.
  ],
) <thm:wilson-g-matrix>

#corollary(
  [
    The A-matrix
    $
    tilde(A)^mu_i equiv delta^(mu nu) tilde(B)^k_nu G_(k i)
    $
    satisfies $tilde(B)^i_mu tilde(A)^mu_j = delta^i_j$,
    and $tilde(A)^mu_i tilde(B)^i_nu$ is the orthogonal projector onto the vibrational subspace $(ker tilde(bold(B)))^perp$,
    where $ker tilde(bold(B))$ is spanned by infinitesimal translations and rotations.
  ],
  title: "A-matrix",
  proof: [
      Apply @thm:lift (a) and (b) with $bold(B) = tilde(bold(B))$ and $G^(mu nu) = delta^(mu nu)$ (@prop:mass-weighted-metric).
      Each $q^i$ is invariant to overall translation and rotation,
      so its derivative along an infinitesimal translation or rotation vanishes and these lie in $ker tilde(bold(B))$.
      By rank-nullity, $dim ker tilde(bold(B)) = 3N - M$,
      which is the number of independent infinitesimal translations and rotations,
      so they span the kernel.
  ],
) <cor:a-matrix>

#proposition(
  [
    For Cartesian velocities orthogonal to $ker tilde(bold(B))$
    (no infinitesimal overall translation or rotation, i.e. the linearized Eckart conditions),
    $
    T = 1/2 G_(i j) dot(q)^i dot(q)^j.
    $
  ],
  title: "Kinetic energy in internal coordinates",
  proof: [
      By @prop:displacements-push-forward, $dot(q)^i = tilde(B)^i_mu dot(tilde(q))^mu$.
      If $dot(tilde(bold(q))) perp ker tilde(bold(B))$, then
      $dot(tilde(bold(q))) = tilde(bold(A)) tilde(bold(B)) dot(tilde(bold(q))) = tilde(bold(A)) dot(bold(q))'$ by @cor:a-matrix,
      and by @thm:lift (c),
      $T
      = 1/2 physica.iprod(dot(tilde(bold(q))), dot(tilde(bold(q))))
      = 1/2 physica.iprod(tilde(bold(A)) dot(bold(q))', tilde(bold(A)) dot(bold(q))')
      = 1/2 G_(i j) dot(q)^i dot(q)^j$.
  ],
) <prop:kinetic-energy-in-internals>


// ============================================================================
#pagebreak()
== Part IV: Vibrational Analysis
// ============================================================================

_Goal:_ transform the gradient and Hessian into internal coordinates, set up the GF eigenproblem,
and project the gradient direction out of the Hessian.

#definition(
  [
    The gradient and Hessian in each coordinate system are defined by the Taylor expansion of the potential energy about the reference geometry:
    $
    V &= V_0 + g_mu q^mu + 1/2 H_(mu nu) q^mu q^nu + cal(O)(bold(q)^3) \
    V &= V_0 + tilde(g)_mu tilde(q)^mu + 1/2 tilde(H)_(mu nu) tilde(q)^mu tilde(q)^nu + cal(O)(tilde(bold(q))^3) \
    V &= V_0 + g_i q^i + 1/2 H_(i j) q^i q^j + cal(O)(bold(q)'^3)
    $
  ],
  title: "Gradient and Hessian",
) <def:gradient-and-hessian>

#proposition(
  [
    $
    tilde(g)_mu = m_((mu))^(-1/2) g_mu
    quad quad
    tilde(H)_(mu nu) = m_((mu))^(-1/2) m_((nu))^(-1/2) H_(mu nu)
    $
  ],
  title: "Mass-weighted gradient and Hessian",
  proof: [
      The Taylor coefficients are the derivatives at the reference geometry,
      e.g. $g_mu = partial V slash partial q^mu$.
      The map $tilde(q)^mu -> q^mu = m_((mu))^(-1/2) tilde(q)^mu$ is linear,
      so @prop:gradients-pull-back and @prop:second-derivatives (with $C = 0$) apply with Jacobian $m_((mu))^(-1/2) delta^mu_nu$.
  ],
) <prop:mass-weighted-gradient-and-hessian>

#theorem(
  [
    $
    g_i = tilde(g)_mu tilde(A)^mu_i
    $
  ],
  title: "Internal-coordinate gradient",
  proof: [
      The potential is invariant to overall translation and rotation,
      so near the reference geometry it depends on $tilde(q)^mu$ only through the $q^i$.
      By @prop:gradients-pull-back, $tilde(g)_mu = g_k tilde(B)^k_mu$.
      Contracting with $tilde(A)^mu_i$ and using @cor:a-matrix gives $tilde(g)_mu tilde(A)^mu_i = g_k delta^k_i = g_i$.
  ],
) <thm:internal-gradient>

#theorem(
  [
    $
    H_(i j) = (tilde(H)_(mu nu) - g_k tilde(C)^k_(mu nu)) tilde(A)^mu_i tilde(A)^nu_j
    $
    The correction term arises because the map to internal coordinates is non-linear (@prop:second-derivatives).
  ],
  title: "Internal-coordinate Hessian",
  proof: [
      As in @thm:internal-gradient, @prop:second-derivatives gives
      $tilde(H)_(mu nu) - g_k tilde(C)^k_(mu nu) = H_(k l) tilde(B)^k_mu tilde(B)^l_nu$.
      Contracting with $tilde(A)^mu_i tilde(A)^nu_j$ and using @cor:a-matrix gives the result.
  ],
) <thm:internal-hessian>

#definition(
  [
    The _GF matrix_ is the internal-coordinate Hessian with its first index raised,
    $
    (bold(G F))^i_j equiv G^(i k) H_(k j),
    $
    a linear map on internal-coordinate displacements.
    Its eigenvalues are the squared harmonic frequencies $omega^2$.
  ],
  title: "GF matrix",
) <def:gf-matrix>

#proposition(
  [
    Let $tilde(P)^mu_nu = tilde(A)^mu_i tilde(B)^i_nu$.
    The eigenvalues of $G^(i k) H_(k j)$ are the eigenvalues of
    $tilde(P)^rho_mu (tilde(H)_(rho sigma) - g_k tilde(C)^k_(rho sigma)) tilde(P)^sigma_nu$
    restricted to the vibrational subspace.
    At a stationary point, these are the eigenvalues of the projected mass-weighted Hessian.
  ],
  title: "GF and mass-weighted Cartesian eigenvalues",
  proof: [
      Let $K_(mu nu) = tilde(H)_(mu nu) - g_k tilde(C)^k_(mu nu) = H_(k l) tilde(B)^k_mu tilde(B)^l_nu$ (proof of @thm:internal-hessian).
      Since $tilde(B)^k_rho tilde(P)^rho_mu = tilde(B)^k_mu$ by @cor:a-matrix,
      $tilde(P)^rho_mu K_(rho sigma) tilde(P)^sigma_nu = K_(mu nu)$;
      the projectors only make explicit that $K$ vanishes on $ker tilde(bold(B))$.
      Raise the first index of $K$ with $delta^(mu nu)$ to get a linear map $bold(K)$ on $V$.
      For any internal $u^j$,
      $delta^(mu rho) K_(rho nu) tilde(A)^nu_j u^j = delta^(mu rho) tilde(B)^k_rho H_(k j) u^j$
      and
      $tilde(A)^mu_i u^i = delta^(mu rho) tilde(B)^k_rho G_(k i) u^i$.
      Since $bold(beta) tilde(bold(B)) = bold(0)$ only if $bold(beta) = bold(0)$ (@prop:gradients-pull-back),
      $bold(K) tilde(bold(A)) bold(u)' = lambda tilde(bold(A)) bold(u)'$ if and only if $H_(k j) u^j = lambda G_(k i) u^i$,
      i.e. $G^(i k) H_(k j) u^j = lambda u^i$.
      By @thm:lift (b), $tilde(bold(A))$ maps internal displacements bijectively onto $(ker tilde(bold(B)))^perp$,
      so the two eigenproblems are equivalent.
      At a stationary point, $g_k = 0$ and $K_(mu nu) = tilde(H)_(mu nu)$.
  ],
) <prop:gf-and-cartesian-eigenvalues>

#definition(
  [
    For $g_i != 0$, with $g^i = G^(i j) g_j$ and $physica.iprod(bold(g)', bold(g)') = G^(i j) g_i g_j$,
    the gradient-direction projector and its complement are
    $
    (bold(P)_bold(g))^i_j = frac(g^i g_j, physica.iprod(bold(g)', bold(g)'))
    quad quad
    bold(Q)_bold(g) = bold(1) - bold(P)_bold(g).
    $
  ],
  title: "Gradient-direction projector",
) <def:gradient-direction-projector>

#theorem(
  [
    The projected Hessian
    $
    H^bold(Q)_(i j) = (Q_bold(g))^k_i H_(k l) (Q_bold(g))^l_j
    $
    gives a GF matrix $G^(i k) H^bold(Q)_(k j)$ with eigenvector $g^i$ of eigenvalue $0$.
    Every eigenvector $v^i$ with non-zero eigenvalue satisfies $g_i v^i = 0$,
    and these $M - 1$ eigenvalues are the generalized frequencies $omega^2$ for motion orthogonal to the gradient.
  ],
  title: "Projected Hessian",
  proof: [
      Write $bold(Q) = bold(Q)_bold(g)$, so that $Q^l_j = delta^l_j - g^l g_j slash physica.iprod(bold(g)', bold(g)')$.
      Then $Q^l_j g^j = g^l - g^l = 0$,
      so $H^bold(Q)_(k j) g^j = 0$ and $g^i$ is an eigenvector of eigenvalue $0$.
      The matrix $G^(i k) H^bold(Q)_(k j)$ is self-adjoint with respect to $G_(i j)$,
      because $G_(l i) G^(i k) H^bold(Q)_(k j) = H^bold(Q)_(l j)$ is symmetric.
      It therefore has a $G$-orthogonal eigenbasis containing $g^i$,
      and the remaining $M - 1$ eigenvectors satisfy $G_(i j) g^i v^j = g_j v^j = 0$.
      Every eigenvector with $lambda != 0$ is of this kind, since
      $lambda g_i v^i = g^k H^bold(Q)_(k j) v^j = 0$.
      For such $v^i$, $Q^l_j v^j = v^l$, so $H^bold(Q)$ agrees with $H$ on the hyperplane orthogonal to the gradient.
  ],
) <thm:projected-hessian>

#remark(
  [
    _To investigate:_ the relation to Cartesian gradient projection (Miller, Handy, and Adams).
    Note that $tilde(A)^mu_i g^i = tilde(g)^mu$, so the gradient directions agree.
    By @prop:gf-and-cartesian-eigenvalues, however, the internal-coordinate result carries the curvature term $g_k tilde(C)^k_(mu nu)$,
    so projected frequencies away from stationary points depend on the choice of coordinates.
  ],
  title: "Comparison with Cartesian projection",
) <rem:comparison-with-cartesian-projection>
