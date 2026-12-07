#import "/lib.typ": *
#show: note


= Partition Functions and Thermodynamic Functions

This note derives the thermodynamic functions of an ideal gas from its molecular partition function, gives the standard partition functions of a molecule, and combines the partition functions of several conformers into one.
It merges three older drafts ("Partition Functions", "Thermodynamic Functions from the Partition Function" and "Formulas for Thermodynamic Functions"), which follow Irikura's Appendix B, "Essential Statistical Thermodynamics".


// ============================================================================
== Part I: Thermodynamics
// ============================================================================

_Goal:_ collect the classical thermodynamic relations that the partition function formulas are matched against.

#definition(
  [
    Changes in internal energy are dictated by heat and work.
    $
    dif U = delta Q - delta W
    quad quad
    delta Q = T dif S
    quad quad
    delta W
    =
    sum_(i=1)^n F_i dif D_i
    +
    sum_(i=1)^m D'_i dif F'_i
    $
    The heat is expressed in terms of entropy, which is thermodynamically defined by $dif S = hfrac(delta Q, T)$.
    The work is expressed in terms of generalized displacements, $(D_1, ..., D_n, D'_1, ..., D'_m)$,
    and their conjugate generalized forces, $(F_1, ..., F_n, F'_1, ..., F'_m)$,
    so the system has $1 + n + m$ degrees of freedom.
    Displacements are extensive (they scale with system size), whereas forces are intensive (independent of system size).
    For a gas mixture without external fields, the only work terms are pressure-volume work, $P dif V$, and chemical work, $-mu_i dif N_i$.
    $
    dif U
    =
    T dif S
    -
    P dif V
    +
    sum_i mu_i dif N_i
    $
    The natural variables of $U$ are then $(S, V, {N_i})$.
    Without chemical reactions, ${N_i}$ is fixed and there are only two degrees of freedom.
  ],
  title: "First Law of Thermodynamics",
) <def:first-law>

#definition(
  [
    Legendre transforms of $U$ exchange its natural variables.
    #align(center)[
      #table(
        columns: 4,
        stroke: none,
        table.header(
          [*potential*], [*definition*], [*differential*], [*natural variables*],
        ),
        [internal energy], [], $dif U = T dif S - P dif V$, $(S, V)$,
        [enthalpy], $H eq.def U + P V$, $dif H = T dif S + V dif P$, $(S, P)$,
        [Gibbs energy], $G eq.def H - T S$, $dif G = - S dif T + V dif P$, $(T, P)$,
      )
    ]
    The natural variables matter when one of them is held constant.
  ],
  title: "Thermodynamic Potentials",
) <def:potentials>

#proposition(
  [
    At constant volume, heat flows into internal energy; at constant pressure, it flows into enthalpy.
    $
    (delta Q)_V = (dif U)_V
    quad quad
    (delta Q)_P = (dif H)_P
    $
  ],
  title: "Heat at Constant Volume or Pressure",
  proof: [
    This follows from @def:first-law and @def:potentials, since $delta Q = T dif S$.
  ],
) <prop:heat-potentials>

#lemma(
  [
    If $z = z(x, y)$ is differentiable in both $x$ and $y$, then
    $
    physica.dv(z, x)
    =
    physica.pdv(z, x)
    +
    physica.pdv(z, y)
    physica.dv(y, x)
    quad quad arrow.double quad quad
    (physica.dv(z, x))_y
    =
    physica.pdv(z, x)
    thick .
    $
  ],
  title: "Partial Derivative Chain Rule",
) <lem:partial-derivative-chain-rule>

#definition(
  [
    $
    C_V
    eq.def
    (frac(delta Q, dif T))_V
    =
    physica.pdv(U, T)
    quad quad
    C_P
    eq.def
    (frac(delta Q, dif T))_P
    =
    physica.pdv(H, T)
    $
    The second equality in each follows from @prop:heat-potentials and @lem:partial-derivative-chain-rule, with $U = U(T, V)$ and $H = H(T, P)$.
  ],
  title: "Heat Capacity",
) <def:heat-capacity>

#proposition(
  [
    For an ideal gas of $N$ molecules,
    $
    H = U + N k_"B" T
    quad quad
    C_P = C_V + N k_"B" .
    $
  ],
  title: "Ideal Gas Relationships",
  proof: [
    Substitute $P V = N k_"B" T$ into $H = U + P V$, then differentiate.
    $U$ of an ideal gas depends only on $T$, so $physica.pdv(U, T)$ is the same at constant $V$ and at constant $P$.
  ],
) <prop:ideal-gas>


// ============================================================================
== Part II: Statistical Mechanics
// ============================================================================

_Goal:_ derive the Boltzmann distribution from the Gibbs entropy, and express the thermodynamic functions of a molecule in terms of its partition function.

An _ensemble_ is a conceptual set of copies of a system, used to describe the states it can be in and their probabilities.
Each kind of ensemble holds three properties of the system fixed, its _state variables_, such as the particle number $N$, the volume $V$ and the temperature $T$.

#figure(
  image("statistical-ensembles.png", width: 80%),
  caption: [
    Five statistical ensembles (Jacob Martin, #link("https://creativecommons.org/licenses/by-sa/4.0/")[CC BY-SA 4.0]).
  ],
)

Two kinds of ensemble matter here.
+ A _microcanonical ensemble_ fixes $(N, V, E)$: a closed system (above, the insulated beaker).
+ A _canonical ensemble_ fixes $(N, V, T)$: a system that exchanges energy but not matter with its surroundings (above, the uninsulated beaker).

#definition(
  [
    $
    S = k_"B" ln Omega
    $
    where $Omega$ is the number of microstates belonging to a macrostate of the system.
  ],
  title: "Boltzmann Entropy",
) <def:boltzmann-entropy>

#definition(
  [
    If the system is in state $i$ with probability $p_i$,
    $
    S eq.def - k_"B" sum_i p_i ln p_i .
    $
    If the states are the $Omega$ microstates of a macrostate, each equally likely (the fundamental postulate of statistical mechanics), then $p_i = Omega^(-1)$ and this is @def:boltzmann-entropy.
  ],
  title: "Gibbs Entropy",
) <def:gibbs-entropy>

#lemma(
  [
    Partition the states into groups $c$, with group probabilities $x_c eq.def sum_(i in c) p_i$ and probabilities within each group $p_(i|c) eq.def hfrac(p_i, x_c)$.
    Then
    $
    S
    =
    sum_c x_c S_c
    -
    k_"B" sum_c x_c ln x_c
    quad quad
    S_c
    eq.def
    - k_"B" sum_(i in c) p_(i|c) ln p_(i|c) .
    $
    The entropy of the whole is the average entropy of its groups, plus the entropy of not knowing which group the system is in.
  ],
  title: "Grouping Property of the Gibbs Entropy",
  proof: [
    For $i in c$, $ln p_i = ln x_c + ln p_(i|c)$.
    Substitute into @def:gibbs-entropy and use $sum_(i in c) p_(i|c) = 1$.
  ],
) <lem:grouping>

#proposition(
  [
    The probabilities that maximize the Gibbs entropy subject to $sum_i p_i = 1$ and a fixed mean energy $sum_i p_i E_i = physica.expval(E)$ are
    $
    p_i
    =
    frac(e^(-beta E_i), q)
    quad quad
    q
    =
    sum_i e^(-beta E_i)
    $
    where $beta$ is a Lagrange multiplier, and $beta = hfrac(1, k_"B" T)$.
  ],
  title: "Boltzmann Distribution",
  proof: [
    Maximize the Lagrangian (dropping $k_"B"$, which doesn't change the maximum)
    $
    cal(L)
    =
    underbrace(- sum_i p_i ln p_i, "Gibbs entropy")
    +
    underbrace(alpha (1 - sum_i p_i), "normalization")
    +
    underbrace(beta (physica.expval(E) - sum_i p_i E_i), "mean energy") .
    $
    Setting $physica.pdv(cal(L), p_i) = -(1 + ln p_i + alpha + beta E_i)$ to zero gives $p_i = e^(-(1 + alpha)) e^(-beta E_i)$.
    Normalization fixes $q eq.def e^(1 + alpha) = sum_i e^(-beta E_i)$.
    To identify $beta$, substitute $ln p_i = -beta E_i - ln q$ into the entropy: $S slash k_"B" = ln q + beta physica.expval(E)$.
    Since $physica.pdv(ln q, beta) = -physica.expval(E)$,
    $
    frac(1, k_"B") physica.dv(S, physica.expval(E))
    =
    (physica.pdv(ln q, beta) + physica.expval(E)) physica.dv(beta, physica.expval(E))
    +
    beta
    =
    beta .
    $
    At fixed volume, thermodynamics gives $physica.pdv(S, U) = hfrac(1, T)$ (@def:first-law), so $beta = hfrac(1, k_"B" T)$.
  ],
  proof-style: "inline",
) <prop:boltzmann>

#definition(
  [
    The partition function is the normalization constant of the Boltzmann distribution (@prop:boltzmann) in the canonical ensemble.
    $
    p_i eq.def frac(e^(-hfrac(E_i, k_"B" T)), q)
    quad quad
    q eq.def sum_i e^(-hfrac(E_i, k_"B" T))
    quad quad
    E_i eq.def E_i^"abs" - E_0
    $
    Each energy $E_i$ is relative to the zero energy $E_0$, normally the zero-point-corrected energy $E_0 = E_"elec" + E_"zpv"$; adding $E_0$ gives the absolute energy $E_i^"abs"$.
    The internal energy and entropy of the ensemble are
    $
    U eq.def E_0 + sum_i p_i E_i
    quad quad
    S eq.def - k_"B" sum_i p_i ln p_i .
    $
  ],
  title: "Partition Function",
) <def:partition-function>

#proposition(
  [
    $
    T physica.pdv(ln q, T)
    =
    frac(sum_i p_i E_i, k_"B" T)
    $
  ],
  title: "Partition Function Logarithm Derivative",
  proof: [
    $
    physica.pdv(ln q, T)
    =
    frac(1, q) sum_i physica.pdv(, T) e^(-hfrac(E_i, k_"B" T))
    =
    frac(1, q) sum_i e^(-hfrac(E_i, k_"B" T)) frac(E_i, k_"B" T^2)
    =
    frac(sum_i p_i E_i, k_"B" T^2)
    $
  ],
  proof-style: "inline",
) <prop:log-derivative>

#proposition(
  [
    For one molecule of an ideal gas,
    $
    U &= E_0 + k_"B" T^2 physica.pdv(ln q, T) \
    H &= E_0 + k_"B" T (1 + T physica.pdv(ln q, T)) \
    C_V &= k_"B" (2 T physica.pdv(ln q, T) + T^2 physica.pdv(ln q, T, 2)) \
    C_P &= k_"B" (1 + 2 T physica.pdv(ln q, T) + T^2 physica.pdv(ln q, T, 2)) \
    S &= k_"B" (ln q + T physica.pdv(ln q, T)) .
    $
  ],
  title: "Thermodynamic Functions (Per Molecule)",
  proof: [
    $U$: rearrange @prop:log-derivative.
    $H$ and $C_P$: @prop:ideal-gas with $N = 1$.
    $C_V$: differentiate $U$ (@def:heat-capacity).
    $S$: by @def:partition-function, $ln p_i = -hfrac(E_i, k_"B" T) - ln q$, so $- sum_i p_i ln p_i = ln q + hfrac(sum_i p_i E_i, k_"B" T)$; then use @prop:log-derivative.
  ],
) <prop:functions-per-molecule>


// ============================================================================
== Part III: Molar Standard-State Functions
// ============================================================================

_Goal:_ go from one molecule to a mole of ideal gas at standard pressure.

#definition(
  [
    $
    q = q_"trans" q_"rovib" q_"elec"
    quad quad
    overline(q) eq.def frac(q, V) = overline(q)_"trans" q_"rovib" q_"elec"
    $
    Only the translational factor depends on the volume, so the partition function per unit volume, $overline(q)$, is independent of it.
  ],
  title: "Partition Function Per Unit Volume",
) <def:per-volume>

#proposition(
  [
    $
    Q eq.def frac(q^N, N!)
    quad quad arrow.double quad quad
    ln Q approx N (1 - ln N + ln q)
    $
    $Q$ is the partition function of $N$ indistinguishable molecules; $N = N_"A"$ gives one mole.
  ],
  title: "Partition Function (Per Mole)",
  proof: [
    Expand $ln Q = N ln q - ln N!$ and use Stirling's approximation, $ln N! approx N ln N - N$.
  ],
) <prop:per-mole>

#proposition(
  [
    For one mole in the volume $V^circle.small$ it occupies at the standard pressure $P^circle.small$,
    $
    Q^circle.small eq.def Q(V^circle.small)
    quad quad
    P^circle.small V^circle.small = N_"A" k_"B" T
    quad quad arrow.double quad quad
    ln Q^circle.small
    =
    N_"A" (1 + ln v^circle.small + ln overline(q))
    quad quad
    v^circle.small eq.def frac(k_"B" T, P^circle.small) .
    $
    $v^circle.small$ is the volume per molecule, the inverse of the standard-state concentration $c^circle.small = hfrac(P^circle.small, k_"B" T)$.
  ],
  title: "Partition Function (Standard State Per Mole)",
  proof: [
    Substitute $q = overline(q) V^circle.small$ and $N = N_"A"$ into @prop:per-mole, and note $hfrac(V^circle.small, N_"A") = v^circle.small$.
  ],
) <prop:standard-state>

#proposition(
  [
    $
    physica.pdv(ln Q^circle.small, T)
    =
    N_"A" physica.pdv(ln overline(q), T)
    quad quad
    physica.pdv(ln Q^circle.small, T, 2)
    =
    N_"A" physica.pdv(ln overline(q), T, 2)
    $
  ],
  title: "Logarithm Derivatives (Standard State Per Mole)",
  proof: [
    The canonical ensemble is an $N V T$ ensemble, so the volume is held fixed when differentiating with respect to $T$: the $ln v^circle.small$ term is a constant.
    The volume is set to $V^circle.small$ only after differentiating.
  ],
) <prop:standard-state-derivatives>

#proposition(
  [
    With $R = N_"A" k_"B"$ and $E_0$ now the molar zero energy,
    $
    U^circle.small &= E_0 + R T^2 physica.pdv(ln overline(q), T) \
    H^circle.small &= E_0 + R T (1 + T physica.pdv(ln overline(q), T)) \
    C_V^circle.small &= R (2 T physica.pdv(ln overline(q), T) + T^2 physica.pdv(ln overline(q), T, 2)) \
    C_P^circle.small &= R (1 + 2 T physica.pdv(ln overline(q), T) + T^2 physica.pdv(ln overline(q), T, 2)) \
    S^circle.small &= R (1 + ln v^circle.small + ln overline(q) + T physica.pdv(ln overline(q), T)) \
    G^circle.small &= E_0 - R T ln (overline(q) v^circle.small) .
    $
  ],
  title: "Thermodynamic Functions (Standard State Per Mole)",
  proof: [
    @prop:functions-per-molecule holds for any canonical ensemble, so it holds for $N_"A"$ molecules with $Q^circle.small$ in place of $q$ (and $N_"A" k_"B" T$ in place of $k_"B" T$ in $H$, by @prop:ideal-gas).
    Substitute @prop:standard-state and @prop:standard-state-derivatives.
    $G^circle.small = H^circle.small - T S^circle.small$: the $R T$ and $R T^2 physica.pdv(ln overline(q), T)$ terms cancel.
  ],
) <prop:standard-state-functions>

#corollary(
  [
    For a unimolecular change $1 arrow 2$ (for example, from a reactant to a transition state),
    $
    e^(- hfrac(Delta G^circle.small, R T))
    =
    frac(overline(q)_2, overline(q)_1)
    e^(- hfrac(Delta E_0, R T)) .
    $
    This relates the thermodynamic and the partition function forms of the transition-state theory rate constant.
  ],
  title: "Gibbs Energy Difference",
  proof: [
    Take the difference of $G^circle.small$ in @prop:standard-state-functions; $v^circle.small$ cancels.
  ],
) <cor:gibbs-difference>


// ============================================================================
== Part IV: Molecular Partition Functions
// ============================================================================

_Goal:_ derive the standard factors of $overline(q)$ for an ideal-gas molecule.

=== Translational

#lemma(
  [
    $
    integral_(-infinity)^infinity dif x thick e^(- a x^2)
    =
    sqrt(frac(pi, a))
    quad quad
    a > 0
    $
  ],
  title: "Gaussian Integral",
  proof: [
    Square the integral and change to polar coordinates, where $dif x dif y = r dif r dif theta$ (the Jacobian determinant of $(x, y) = (r cos theta, r sin theta)$ is $r cos^2 theta + r sin^2 theta = r$).
    $
    (integral_(-infinity)^infinity dif x thick e^(- a x^2))^2
    =
    integral_0^(2 pi) dif theta
    integral_0^infinity r dif r thick e^(- a r^2)
    =
    2 pi dot frac(1, 2 a) (-e^(-u))|_0^infinity
    =
    frac(pi, a)
    $
    using the substitution $u = a r^2$, $r dif r = hfrac(dif u, 2 a)$.
  ],
  proof-style: "inline",
) <lem:gaussian>

#proposition(
  [
    For a particle of mass $m$,
    $
    overline(q)_"trans"
    =
    (frac(2 pi m k_"B" T, h^2))^(3 slash 2) .
    $
  ],
  title: "Translational Partition Function",
  proof: [
    Evaluate the classical phase-space integral with $E = hfrac(p^2, 2 m)$.
    The integrand doesn't depend on $bold(r)$, so the position integral gives the volume $V$, and the momentum integral is a product of three integrals of @lem:gaussian with $a = hfrac(1, 2 m k_"B" T)$.
    $
    q_"trans"
    =
    frac(1, h^3)
    integral dif^3 bold(r)
    integral dif^3 bold(p) thick
    e^(-hfrac(p^2, 2 m k_"B" T))
    =
    frac(V, h^3)
    (integral_(-infinity)^infinity dif p_x thick e^(-hfrac(p_x^2, 2 m k_"B" T)))^3
    =
    V (frac(sqrt(2 pi m k_"B" T), h))^3
    $
  ],
) <prop:translational>

=== Rotational

#proposition(
  [
    For a rigid rotor with principal moments of inertia $I_A, I_B, I_C$ and rotational constants $A = hfrac(h^2, 8 pi^2 I_A)$ (and likewise $B$, $C$, in energy units), in the classical limit $k_"B" T >> A, B, C$,
    $
    q_"rot"
    =
    frac(sqrt(pi), sigma)
    (frac(8 pi^2 k_"B" T, h^2))^(3 slash 2)
    sqrt(I_A I_B I_C)
    =
    frac(1, sigma)
    sqrt(frac(pi (k_"B" T)^3, A B C))
    quad quad
    q_"rot"^"linear"
    =
    frac(1, sigma)
    frac(k_"B" T, B) .
    $
    The rotational symmetry number $sigma$ counts the orientations that are indistinguishable because identical atoms are exchanged.
  ],
  title: "Rotational Partition Function",
  proof: [
    The classical phase-space integral is over orientations $Omega$ and body-frame angular momenta $bold(L)$, with $E = sum_alpha hfrac(L_alpha^2, 2 I_alpha)$.
    $
    q_"rot"
    =
    frac(1, sigma h^3)
    integral dif Omega
    integral dif^3 bold(L) thick
    e^(-hfrac(E, k_"B" T))
    =
    frac(8 pi^2, sigma h^3)
    product_alpha
    integral_(-infinity)^infinity dif L_alpha thick
    e^(-hfrac(L_alpha^2, 2 I_alpha k_"B" T))
    =
    frac(8 pi^2, sigma h^3)
    product_alpha
    sqrt(2 pi I_alpha k_"B" T)
    $
    The orientation integral is the orientations of a rotation axis (the area of the unit sphere, $4 pi$) times the angles of rotation about it ($2 pi$): $8 pi^2$.
    The momentum integrals are @lem:gaussian.
    A linear rotor has only two rotational degrees of freedom: the orientation integral is $4 pi$ and there are two momentum integrals, which gives $hfrac(8 pi^2 I k_"B" T, sigma h^2)$.
  ],
  proof-style: "inline",
) <prop:rotational>

=== Vibrational (RRHO)

#lemma(
  [
    $
    sum_(n=0)^infinity x^n = frac(1, 1 - x)
    quad quad
    0 <= x < 1
    $
  ],
  title: "Geometric Series",
  proof: [
    With $S_n eq.def 1 + x + dots.c + x^n$, $(1 - x) S_n = 1 - x^(n+1)$, so $S_n = hfrac(1 - x^(n+1), 1 - x)$, which converges to the result as $n arrow infinity$ if $0 <= x < 1$.
  ],
) <lem:geometric-series>

#proposition(
  [
    For harmonic modes with frequencies $nu_i$ and levels $epsilon_n = h nu (n + hfrac(1, 2))$, relative to the zero-point level (whose energy is in $E_0$),
    $
    q_"vib"
    =
    product_i
    frac(1, 1 - e^(-hfrac(h nu_i, k_"B" T))) .
    $
  ],
  title: "Harmonic Vibrational Partition Function",
  proof: [
    For one mode, $q_"mode" = sum_(n=0)^infinity e^(-hfrac(epsilon_n - epsilon_0, k_"B" T)) = sum_(n=0)^infinity (e^(-hfrac(h nu, k_"B" T)))^n$, which is @lem:geometric-series.
    The modes are independent, so their partition functions multiply.
  ],
) <prop:vibrational>

=== One-Dimensional Hindered Rotor

#definition(
  [
    A torsion about a bond $a_1 a_2$, with dihedral angle $tau$, is treated as a one-dimensional rotor in a periodic potential $V(tau)$.
    $
    - frac(physica.hbar^2, 2 mu_"int") physica.dv(psi, tau, 2) + V(tau) psi = E psi
    quad quad
    q_"hr" = frac(1, sigma_"tors") sum_n e^(-hfrac(E_n - E_0, k_"B" T))
    $
    The effective mass $mu_"int"$ is given by @prop:hindered-rotor-mass, and $sigma_"tors"$ is the number of minima over a full turn that are identical by symmetry.
    $q_"hr"$ replaces the harmonic factor of the torsional mode in $q_"vib"$.
  ],
  title: "Hindered Rotor Partition Function",
) <def:hindered-rotor>

#lemma(
  [
    Rotating group 2 (the atoms on the $a_2$ side of the bond) by $tau$ about the bond axis $bold(e)_(a_1 a_2) eq.def hfrac(bold(r)_(a_2) - bold(r)_(a_1), |bold(r)_(a_2) - bold(r)_(a_1)|)$ moves the atoms at the rate
    $
    physica.pdv(bold(r)_i, tau)
    =
    cases(
      bold(e)_(a_1 a_2) times (bold(r)_i - bold(r)_(a_2)) & "if" i in "group 2",
      bold(0) & "otherwise" .
    )
    $
  ],
  title: "Hindered Rotor Dihedral Derivative",
  proof: [
    A rotation by a small angle $delta tau$ about $bold(e)_(a_1 a_2)$ through $bold(r)_(a_2)$ moves $bold(r)_i$ by $delta tau thin bold(e)_(a_1 a_2) times (bold(r)_i - bold(r)_(a_2))$.
  ],
) <lem:dihedral-derivative>

#proposition(
  [
    With the center of mass at the origin, total mass $M$ and inertia tensor $bold(I)$, the internal kinetic energy of the torsion is
    $
    T_"int" = frac(1, 2) mu_"int" dot(tau)^2
    quad quad
    mu_"int" eq.def sum_i m_i bold(l)_("int",i)^2
    quad quad
    bold(l)_("int",i)
    eq.def
    bold(l)_i
    - bold(v)^((tau))
    - bold(omega)^((tau)) times bold(r)_i
    $
    $
    bold(l)_i eq.def physica.pdv(bold(r)_i, tau)
    quad quad
    bold(v)^((tau)) eq.def M^(-1) sum_i m_i bold(l)_i
    quad quad
    bold(omega)^((tau)) eq.def bold(I)^(-1) sum_j m_j bold(r)_j times bold(l)_j
    $
    where $bold(l)_i$ is given by @lem:dihedral-derivative.
  ],
  title: "Hindered Rotor Effective Mass",
  proof: [
    By the chain rule, $dot(bold(r))_i = bold(l)_i dot(tau)$.
    The total kinetic energy, $hfrac(1, 2) sum_i m_i dot(bold(r))_i^2 = hfrac(1, 2) (sum_i m_i bold(l)_i^2) dot(tau)^2$, includes the translation and rotation of the whole molecule that the torsion induces, since moving group 2 moves the center of mass and changes the inertia tensor.
    Remove them: the center-of-mass velocity is $bold(v) = M^(-1) sum_i m_i dot(bold(r))_i$, and the angular velocity about the center of mass is $bold(omega) = bold(I)^(-1) bold(L) = bold(I)^(-1) sum_j m_j bold(r)_j times dot(bold(r))_j$.
    The internal velocities are
    $
    dot(bold(r))_("int",i)
    =
    dot(bold(r))_i
    - bold(v)
    - bold(omega) times bold(r)_i
    =
    bold(l)_("int",i) dot(tau)
    $
    using $bold(v) = bold(v)^((tau)) dot(tau)$ and $bold(omega) = bold(omega)^((tau)) dot(tau)$.
    Then $T_"int" = hfrac(1, 2) sum_i m_i dot(bold(r))_("int",i)^2 = hfrac(1, 2) mu_"int" dot(tau)^2$.
  ],
  proof-style: "inline",
) <prop:hindered-rotor-mass>

=== Bimolecular

#lemma(
  [
    With center-of-mass and relative coordinates and momenta
    $
    bold(R) eq.def frac(m_1 bold(r)_1 + m_2 bold(r)_2, M)
    quad
    bold(r) eq.def bold(r)_1 - bold(r)_2
    quad
    bold(P) eq.def bold(p)_1 + bold(p)_2
    quad
    bold(p) eq.def mu (frac(bold(p)_1, m_1) - frac(bold(p)_2, m_2))
    quad
    M eq.def m_1 + m_2
    quad
    mu eq.def frac(m_1 m_2, M)
    $
    the phase-space volume element is unchanged, $dif^3 bold(r)_1 dif^3 bold(p)_1 dif^3 bold(r)_2 dif^3 bold(p)_2 = dif^3 bold(R) dif^3 bold(P) dif^3 bold(r) dif^3 bold(p)$, and
    $
    frac(p_1^2, 2 m_1) + frac(p_2^2, 2 m_2)
    =
    frac(P^2, 2 M) + frac(p^2, 2 mu) .
    $
  ],
  title: "Center-of-Mass Separation",
  proof: [
    Each transformation acts the same way on the $x$, $y$ and $z$ components, through a $2 times 2$ matrix:
    $(bold(r)_1, bold(r)_2) arrow.bar (bold(R), bold(r))$ through $mat(m_1 slash M, m_2 slash M; 1, -1)$ and
    $(bold(p)_1, bold(p)_2) arrow.bar (bold(P), bold(p))$ through $mat(1, 1; m_2 slash M, -m_1 slash M)$.
    Both determinants are $-1$, so each Jacobian determinant has magnitude $1$.
    For the energy, expand:
    $
    frac(P^2, 2 M)
    &=
    frac(p_1^2 + p_2^2, 2 M)
    +
    frac(bold(p)_1 dot bold(p)_2, M)
    \
    frac(p^2, 2 mu)
    &=
    frac(m_2, m_1) frac(p_1^2, 2 M)
    +
    frac(m_1, m_2) frac(p_2^2, 2 M)
    -
    frac(bold(p)_1 dot bold(p)_2, M) .
    $
    Adding them, the cross terms cancel and $(1 + hfrac(m_2, m_1)) hfrac(p_1^2, 2 M) = hfrac(p_1^2, 2 m_1)$ (and likewise for $p_2$).
  ],
  proof-style: "inline",
) <lem:com-separation>

#proposition(
  [
    For two molecules with masses $m_1, m_2$ and internal partition functions $q_1^"int", q_2^"int"$,
    $
    overline(q)_1 overline(q)_2
    =
    overline(q)_"trans" (M)
    dot
    overline(q)_(1,2)
    quad quad
    overline(q)_(1,2)
    eq.def
    overline(q)_"trans" (mu)
    q_1^"int"
    q_2^"int"
    $
    where $overline(q)_"trans" (m)$ is @prop:translational for mass $m$.
    $overline(q)_(1,2)$ is the partition function of the pair in its center-of-mass frame, per unit volume of the relative coordinate.
    It can be compared directly with the internal partition function of a complex or product formed from the pair, since both share the center-of-mass factor $overline(q)_"trans" (M)$.
  ],
  title: "Bimolecular Partition Function",
  proof: [
    By @lem:com-separation, the two-particle phase-space integral factors into a center-of-mass integral and a relative integral, each a translational integral (@prop:translational) with mass $M$ and $mu$.
    Equivalently, $m_1 m_2 = M mu$, so $overline(q)_"trans" (m_1) overline(q)_"trans" (m_2) = overline(q)_"trans" (M) overline(q)_"trans" (mu)$.
  ],
) <prop:bimolecular>


// ============================================================================
== Part V: Boltzmann Sums of Partition Functions
// ============================================================================

_Goal:_ combine partition functions that each have their own zero energy, such as those of a molecule's conformers, into one, and get the temperature derivatives of its logarithm that the formulas of @prop:standard-state-functions need.

Each term $i$ is a set of states with its own partition function $q_i$, relative to its own zero energy, which lies $E_i$ above the common zero energy.
For conformers, $q_i$ is the partition function of conformer $i$ and $E_i$ is its zero-point-corrected energy above the lowest conformer.
For electronic levels, $q_i = g_i$ is the level's degeneracy.

#definition(
  [
    $
    Q
    eq.def
    sum_i q_i e^(-hfrac(E_i, k_"B" T))
    =
    sum_i e^(a_i)
    quad quad
    a_i eq.def ln q_i - frac(E_i, k_"B" T)
    quad quad
    p_i eq.def frac(q_i e^(-hfrac(E_i, k_"B" T)), Q) = frac(e^(a_i), Q)
    $
    $p_i$ is the probability of finding the system in term $i$ (for conformers, its population).
  ],
  title: "Boltzmann Sum",
) <def:boltzmann-sum>

#lemma(
  [
    $
    physica.pdv(a_i, T) = physica.pdv(ln q_i, T) + frac(E_i, k_"B" T^2)
    quad quad
    physica.pdv(a_i, T, 2) = physica.pdv(ln q_i, T, 2) - frac(2 E_i, k_"B" T^3)
    $
  ],
  title: "Exponent Derivatives",
  proof: [
    Differentiate @def:boltzmann-sum twice; $E_i$ doesn't depend on $T$.
  ],
) <lem:exponent-derivatives>

#lemma(
  [
    $
    physica.pdv(p_i, T)
    =
    p_i (physica.pdv(a_i, T) - physica.pdv(ln Q, T))
    $
  ],
  title: "Probability Derivative",
  proof: [
    $
    physica.pdv(p_i, T)
    =
    - frac(e^(a_i), Q^2) physica.pdv(Q, T)
    + frac(e^(a_i), Q) physica.pdv(a_i, T)
    =
    - p_i physica.pdv(ln Q, T)
    + p_i physica.pdv(a_i, T)
    $
  ],
  proof-style: "inline",
) <lem:probability-derivative>

#proposition(
  [
    $
    physica.pdv(ln Q, T)
    &=
    sum_i p_i physica.pdv(a_i, T)
    \
    physica.pdv(ln Q, T, 2)
    &=
    sum_i p_i ((physica.pdv(a_i, T))^2 + physica.pdv(a_i, T, 2))
    -
    (physica.pdv(ln Q, T))^2
    $
    The first derivative is the $p_i$-weighted mean of the $physica.pdv(a_i, T)$; the second is the mean of the $physica.pdv(a_i, T, 2)$ plus the variance of the $physica.pdv(a_i, T)$.
  ],
  title: "Boltzmann Sum Logarithm Derivatives",
  proof: [
    First derivative:
    $
    physica.pdv(ln Q, T)
    =
    frac(1, Q) physica.pdv(Q, T)
    =
    frac(1, Q) sum_i e^(a_i) physica.pdv(a_i, T)
    =
    sum_i p_i physica.pdv(a_i, T) .
    $
    Second derivative: differentiate the first with @lem:probability-derivative.
    $
    physica.pdv(ln Q, T, 2)
    &=
    sum_i (physica.pdv(p_i, T) physica.pdv(a_i, T) + p_i physica.pdv(a_i, T, 2))
    \ &=
    sum_i p_i ((physica.pdv(a_i, T))^2 + physica.pdv(a_i, T, 2))
    -
    (sum_i p_i physica.pdv(a_i, T)) physica.pdv(ln Q, T)
    $
    and the last sum is $physica.pdv(ln Q, T)$ again.
  ],
  proof-style: "inline",
) <prop:boltzmann-sum-derivatives>

#remark(
  [
    In code, $ln Q = op("logsumexp")_i a_i$ and $p_i = op("softmax")_i a_i$, which stay finite when the $q_i$ are large or the $E_i slash k_"B" T$ are large.
    With @lem:exponent-derivatives, @prop:boltzmann-sum-derivatives gives $ln Q$ and its first two derivatives from those of each $ln q_i$, which is what the formulas of @prop:standard-state-functions take.
  ],
  title: "Numerical Evaluation",
) <rem:boltzmann-sum-numerics>
