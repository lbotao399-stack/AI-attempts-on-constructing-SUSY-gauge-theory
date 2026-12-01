# From a lattice integral to four-dimensional supersymmetric Yang–Mills

**Audit date:** 24 November 2026. **Initial repository revision inspected:**
`a906e910d2fc2071a1dd763c7529450d75d7cdbc`; reconciled through
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73` in
`lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`.
The earlier `continuum_20261123` and `ultraviolet_20261123` research
contributions were also inspected; those remain separate contributions
where they have not been merged. This starts from an independent reading
audit and incorporates the 24 November results in this directory. It is
not a verification of every analytic statement in the repository.

## What the target means

The target is the untwisted four-dimensional theory with gauge group
SU(2), a gauge field, and one massless adjoint Majorana gluino. A finite
lattice replaces the space of gauge fields by finitely many SU(2) link
variables. Its bosonic integration is an ordinary compact-group Haar
integral. Fermion integration is a finite Grassmann integral, or a
specified continuum-fermion determinant construction over the gauge
lattice. The repository makes the latter precise through its cell
average and auxiliary-cutoff limit.

A nonzero finite-volume partition function permits normalized
expectation values. This is already useful, but is only the starting
point of a continuum construction. At physical spacing `a = ell/N`,
the number of gauge sites is `V = N^4`. Sending `a` to zero increases the
number of integration variables without bound. The required limit is a
joint hierarchy of gauge and gluino correlation distributions at fixed
physical separations, together with their renormalized coincident
extensions. A weak limit of some bounded link observables does not give
this hierarchy.

The hierarchy must admit a positive Hilbert-space reconstruction, be
local and Poincare covariant after continuation to real time, have
nontrivial interactions, and carry all four real supercharges. Charge
operators require a common dense domain and an actual algebra on that
domain. Conservation of a formally written current or a nilpotent
formal differential is insufficient.

The desired algebra uses the two-component charges `Q_alpha` and their
adjoints `bar Q_dot_beta`; `P_mu` generates spacetime translations and
`sigma^mu` are the spinor matrices in this convention. On a common
physical domain, with normalization fixed by the translation generator,

\[
\{Q_\alpha,\bar Q_{\dot\beta}\}
 =2\sigma^\mu_{\alpha\dot\beta}P_\mu,
\qquad
\{Q_\alpha,Q_\beta\}=0,
\qquad
\{\bar Q_{\dot\alpha},\bar Q_{\dot\beta}\}=0.
\]

Gauge transformations and field equations occur in intermediate
field-level closure statements. Gauge-invariant physical observables
must carry the corresponding physical algebra. A vacuum annihilated by
the supercharges is an additional assertion included in the final row
of the rubric below.

### The finite-dimensional starting point

In the Wilson route, a link variable `U` is the parallel transport along
one edge, and a plaquette is its ordered product around one elementary
square. A Wilson action sums a nonnegative function of these plaquettes.
The gluino `lambda` is an adjoint Majorana Grassmann field. `D_W` is its
Wilson hopping operator and `C` is charge conjugation. With a fixed
Berezin orientation the fermion integral is exactly

\[
\int \mathrm d\lambda\,
 e^{-\lambda^T C D_W\lambda/2}
 =\operatorname{Pf}(C D_W),
\qquad
\operatorname{Pf}(C D_W)^2=\det(C D_W).
\]

This is why a Pfaffian enters the gauge integral. It can have either
sign at individual Wilson backgrounds even when the complete integral
is positive. Normalization and positivity of the joint reflected
functional must be proved with the same fermion and gauge actions.
Ordinary gauge-weight positivity alone is not that assertion.

The native route couples a reconstructed smooth gauge connection to
continuum fermions and uses a covariant cell average to obtain its site
operator. Its full weight also has the gapped fine-fermion factor; the
site Pfaffian alone would omit it. Two different lengths enter: the
physical gauge spacing `a` and an auxiliary fermion resolution `h`.
The proved removal of `h` at fixed `a` leaves a perfectly definite gauge
lattice. The physical continuum theorem still requires `a` to tend to
zero while keeping correlation separations fixed.

### Why asymptotic freedom is only one part

For a running gauge coupling `g(mu)` at inverse length `mu`, the
one-loop equation with the project's coefficient six is

\[
\mu\frac{\mathrm dg}{\mathrm d\mu}
 =-\frac6{16\pi^2}g^3.
\]

Within that explicitly truncated equation, differentiation and
integration give exactly

\[
\frac{\mathrm d(g^{-2})}{\mathrm d\log\mu}
 =\frac3{4\pi^2},
\qquad
\frac1{g^2(\mu)}
 =\frac1{g^2(\mu_0)}
  +\frac3{4\pi^2}\log\frac\mu{\mu_0}.
\]

The full nonperturbative bare-coupling trajectory is not specified by
this truncated equation. Even given a trajectory, one must prove that
integrating every additional scale changes each renormalized physical
correlation by a summable error. This is the substantive passage from
asymptotic freedom to constructive existence.

For example, if `F` denotes the gauge curvature, a local continuum
energy-density correlation is a limit of suitably renormalized lattice
insertions with leading local scale `a^{-4}` at each point. A bound on
the unrescaled energy of one plaquette tending to zero does not imply
that this two-point distribution, or its coincident extension, exists.

## Why supersymmetry is difficult on a lattice

Ordinary lattice differences do not obey the ordinary product rule.
For two lattice fields, with forward difference explicitly written,

\[
\begin{split}
&\frac{f(x+a)h(x+a)-f(x)h(x)}a
-\frac{f(x+a)-f(x)}a h(x)
-f(x)\frac{h(x+a)-h(x)}a\\
&\qquad =\frac{[f(x+a)-f(x)][h(x+a)-h(x)]}{a}.
\end{split}
\]

The right side does not vanish at finite spacing. Supersymmetry closes
on translations, so the missing product rule enters interacting
supersymmetry identities. The Kato–Sakamoto–So no-go theorem states the
corresponding incompatibility of translation invariance, locality and
the Leibniz rule under its stated lattice hypotheses. It is not a
no-go theorem for a supersymmetric continuum limit or for every
possible deformed lattice symmetry.

Pure N=1 Yang–Mills is favorable because its only relevant physical
supersymmetry-breaking action counterterm is the gluino mass, assuming
the specified gauge and lattice symmetries. A chirally symmetric
regulator can forbid it; Wilson fermions instead require a critical
mass tuning. Current renormalization and contact terms are additional
questions even after action counterterms have been classified.

Suzuki's theorem proves equality of the chiral and supersymmetric
mass-subtraction conditions **to all orders of perturbation theory**.
The paper's Note added in proof explicitly specifies an equality of
power series in the bare coupling. It supplies neither a
nonperturbative joint continuum limit nor uniform composite-insertion
estimates.

## What has been achieved

1. **A substantial finite-cutoff definition.** The native route has
   compact fundamental-admissible gauge integration, a globally
   specified adjoint fermion measure, removal of the auxiliary gluino
   cutoff, and a nonzero massless finite-volume normalization. Source
   polynomials keep Pfaffian minors even when the vacuum Pfaffian
   vanishes.

2. **Local and perturbative structure.** The repository has the
   one-loop pure SU(2) supersymmetric coefficient 6, detailed classical
   Ward calculations, and an all-field-order classical BV construction
   near flat backgrounds. A chosen finite-volume density yields a
   quantum BV germ. Its identification with the compact physical
   measure remains open.

3. **Some uniform estimates.** The latest main branch proves
   coercivity of the matched gauge action by the full elementary
   plaquette energy. Its sector estimates match the extensive powers
   of the coupling in the source-free and charge-one integrals.
   Separate research supplies bounds for the gapped fine-fermion
   determinant remainder, including rooted local bounds independent of
   total volume. The [new background-response theorem](background_locality.md)
   additionally bounds their dependence on every original gauge link,
   with exponential suppression of distant-link responses. None is a
   complete induction of the interacting joint measure through all scales.

4. **A real chiral observable at fixed cutoff.** The two same-chirality
   gluino bilinears at separated physical profiles have a strictly
   positive finite-cutoff correlation. The numerator lives in charge
   one and saturates four chiral zero modes; the massless vacuum
   normalization lives in charge zero. This is stronger than a
   determinant calculation on one background.

5. **Two routes with different strengths.** The native fermion operator
   supplies the chiral selection rule. A Wilson Majorana route supplies
   a [direct positive one-step transfer operator](all_slab_majorana_transfer.md)
   and strict integrated normalization on every finite open temporal
   slab for hopping parameters from zero to one sixth. The latter has
   an unresolved interacting critical mass. These results do not yet
   describe one regulator with every required property.

## The earlier massless sector bound and what it leaves open

Use the existing notation: `Z_0(g)` is the massless vacuum integral,
`O_a(f)` is the physical chiral mass insertion, and `f,h` are the
separated nonnegative profiles. The newest sector theorem gives

\[
\begin{split}
(bg)^{9V+3}(g/N)^{60}&\le Z_0(g)\le(Bg)^{9V-9},\\
(bg)^{9V+3}e^{-C/g^2}
&\le a^{-2}Z_0(g)\langle O_a(f)O_a(h)\rangle_{g,0}
\le(Bg)^{9V-9}e^{-4\pi^2/g^2}.
\end{split}
\]

The constants here are exactly the unspecified positive constants in
that theorem, independent of lattice size. Along the test trajectory
`g^2=K/log N`, both logarithms divided by `V log log N` tend to `-9/2`.
Thus a common extensive leading entropy has been identified and
cancelled. What remains is

\[
-\frac C{g^2}-CV+12\log g
\le
\log\frac{\langle O_a(f)O_a(h)\rangle_{g,0}}{a^2}
\le
-\frac{4\pi^2}{g^2}+CV+72|\log g|+60\log N.
\]

At `V=N^4`, the uncertainty `CV` dominates the physical logarithmic
scale. It does not bound the renormalized chiral correlation above and
below by finite nonzero constants. Identifying the same leading free
energy density in two sectors is weaker than controlling their
relative normalization to the precision required by a correlation
function.

The main branch also constructs bounded-action charge-one
configurations whose four zero modes concentrate at one point.
Translation averaging gives an exactly uniform one-site marginal but
a pair law supported on coincident points. Therefore strict positivity
at every cutoff, bounded action and a uniform one-site marginal do not
prove a positive separated continuum correlation.

Its Fourier diagnostic is precise and conditional: the separated
chiral Ward identity for a positive limiting displacement law holds
exactly when that law is a mixture of uniform measure and a point mass
at zero. Equivalently, all its nonzero Fourier coefficients agree.
The dynamical equality of those coefficients and a nonzero uniform
part have not been proved.

## Reconciliation with main revision f554a6a

**24 November 2026; reading reconciliation, not a complete independent
proof audit of the new upstream arguments.** Main advanced to
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73` during this work. The earlier
massless sector estimate with a `CV` logarithmic uncertainty remains a
valid earlier bound, but it no longer describes the strongest available
comparison at positive mass.

The new local-sector argument proves, at the specified bare trajectory
`g^2=K/log N` and lattice mass `m=N^(-p)`,

\[
\left|\log\frac{Z_{m,1}(g)}{Z_{m,0}(g)}\right|
\le C_{K,p}(1+\log N)^5.
\]

This removes the extensive `N^4` loss from that **positive-mass** ratio.
The physical mass is `N^(1-p)/ell`, so the estimate allows a mass tending
to zero in physical units when `p>1`. The bound by the fifth power of a
logarithm still does not determine the sector ratio to the precision
needed for a finite renormalized chiral amplitude.

The massless matching is now much more explicit. Choose `m=N^(-3)`,
`u=m^2=N^(-6)` and `b=N^(-1)(log N)^(-1/4)`, as in the new note.
The massless saturated endpoint in each sector equals its
mass-power-corrected massive integral, multiplied by the massive
expectation of

\[
\prod_{s<b}
\left(\frac{s^2}{s^2+u}\right)^{1/2},
\]

up to a logarithmic error bounded by

\[
C_K\left[N^{-2}+N^{-4}\sqrt{\log N}
                  +(\log N)^{-1/2}\right].
\]

Here the product includes **all** positive-chirality singular values
below the threshold, with their complex multiplicities. Their physical
values obey `s/a < 1/[ell (log N)^(1/4)]`. The count estimate does not
give a fixed number of these modes uniformly in `N`.

For the separated chiral pair, the formula additionally includes the
two-profile zero-mode Gram factor in the charge-one expectation. The
remaining problem is the quotient of these two near-zero spectral
expectations and the spatial distribution of the charge-one zero modes.
The new note exhibits admissible small-action backgrounds on which the
spectral product is exponentially small; its average cannot be bounded
below just by a gauge-action estimate. It also proves a vanishing
total-variation error for the corresponding spectral reweighting on
the **same lattice**. This is not yet a comparison of quantum measures
at two physical spacings.

There is a further correction to the regulator's exact symmetries. On
the explicit constant-link test field, a proper lattice rotation changes
the original based-plaquette action first at degree ten, with
coefficient `1/2` per site. Averaging the four plaquette corners gives
an exactly hypercubic-invariant replacement with the same free Hessian.
It is a new finite-cutoff measure; the stated coercivity, sector and
mass-matching estimates apply with that measure's own expectations.
Continuum equivalence of the two normalized measures is not proved.
The native Dirac block and covariant averages are unchanged, so this
corner repair does not alter the operator hypotheses of the new
background-locality lemma.

The new supercurrent analysis classifies the physical local spinor
terms under the **actual proper hypercubic symmetry** of the repaired
action and its axial symmetry. It still requires a nonperturbative
local expansion of the Ward defect, uniform control of its remainder,
and the full contact identities. It does not construct the continuum
supercharges.

These advances improve the available partial estimates and sharply
identify the remaining infrared problem. They close none of the major
continuum-existence or supercharge-algebra gates. Keeping the coarse
**20/100** proof-work rubric is defensible, provided the rationale is
updated to include these results; that score must not be presented as a
finely calibrated measurement.

Sources at the exact inspected revision:

- [Local massive sector comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/local_sector_comparison.md).
- [Massless endpoint and chiral-pair matching](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/sector_mass_matching.md).
- [Chiral low-eigenvalue count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/chiral_spectral_count.md).
- [Rotation defect and four-corner repair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/plaquette_rotations.md).
- [Supercurrent channels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f554a6aee0f0eb2e94b859e9d5c4d917a316ff73/n1/supercurrent_channels.md).

## Why the current results cannot be promoted to existence

### Finite-volume BV germ versus the physical quantum measure

`finite_volume_quantum_bv.md` constructs a solution after choosing a
residual quantum density and a canonical coordinate change. The
nonconstant scalar inverse already obeys

\[
\|(\partial_z^2 S(0))^{-1}\|\ge \frac{L^2}{16\pi^2}
\]

at equal lattice periods `L` in its stated range. The theorem makes no
uniform continuum estimate for the resulting coordinate change or
quantum coefficients. A small neighborhood of one vacuum also does not
describe the full compact gauge integral, other topological sectors or
large fluctuations.

### Weak coupling versus existence

The one-loop coefficient specifies a candidate ultraviolet running
direction. It does not prove Cauchy convergence of renormalized
correlations. The older dimensionless mean action bound alone also
does not control physically rescaled field-strength moments.

Coefficientwise vanishing in perturbation theory cannot supply a
uniform error bound. For example, for any fixed positive constant
`c`, the function `exp(-c/g^2)` has every coefficient of its formal
power series at `g=0` equal to zero. Along the exactly specified
trajectory `g^2=c/log(1/a)`, one instead has

\[
\frac1a e^{-c/g^2}=1.
\]

This is an example explaining a logical limitation, not evidence of
such a term in the native regulator. An exact appropriate chiral
symmetry rules out a gluino mass; it still leaves the construction of
the remaining continuum distributions to be done.

### Pure Yang–Mills versus gauge plus gluino

The public Yang–Mills group's current assessment accepts a pure
Wilson-gauge construction satisfying the Wightman axioms, while
explicitly leaving mass gap and uniqueness of the infinite-volume
limit open. Its displayed measure does not contain a Majorana
Pfaffian or fermionic source minors. Adding an adjoint fermion changes
the multiscale induction and the running coupling, and cannot be done
by changing one coefficient in the existing theorem. This audit did
not rebuild the released Lean proof.

## Proof gates and an explicit completion score

The following weights are a project-planning judgment. They are not
a mathematical invariant, a probability of eventual success, or a
fraction of elapsed research time. They deliberately put most weight
on the still-missing continuum and algebra theorems. A partially
credited row is not a completed theorem.

| Required gate | Weight | Credited | Current justification and missing step |
|---|---:|---:|---|
| Finite-cutoff gauge-invariant joint functional and all fermionic source insertions | 10 | 10 | Substantial explicit construction and normalization; external reconstruction inputs retained. |
| One regulator with locality, positive reconstruction and controlled mass/chirality | 10 | 4 | Major pieces exist on two routes; the complete conjunction on one route is unproved. |
| Uniform nonperturbative joint gauge–gluino integration through all ultraviolet scales | 25 | 4 | Local determinant, gauge and improved massive-sector estimates exist; lower operator degrees, large fields and near-zero source expectations do not close a common induction. |
| Nontrivial joint continuum hierarchy and infinite-volume state | 20 | 0 | Fixed-background and some normalized subsequence results do not supply the full dynamical hierarchy. |
| Renormalized supercurrents and all supersymmetry Ward identities, including contacts | 20 | 2 | Local classification and finite-order identities exist; uniform composite limits and full contact identities remain open. |
| Hilbert-space supercharges with common domain, exact algebra and a supersymmetric vacuum | 15 | 0 | No such continuum construction has been obtained. |
| **Total** | **100** | **20** | **20/100 on this rubric.** |

The finite-cutoff starting point is well developed. The principal
research problem is now the uniform nonperturbative passage to one
physical continuum theory. Counting the number of files, checked
vertices or finite-lattice certificates would badly overestimate
progress toward that target.

## Ordered next mathematical tasks

1. Choose a single regulator route and keep all needed hypotheses
   attached to it. For the Wilson route prove control of the
   interacting critical mass inside a region where reconstruction is
   available. For the native route prove the required continuum
   positivity or an appropriate universality bridge.
2. Construct one-step integration estimates jointly for the gauge
   variables, the gapped fermionic determinant, the low fermion modes,
   and every source sector. The first four determinant degrees need
   local renormalization; the convergent fifth-order tail does not
   replace this.
3. Close an induction with constants independent of physical cutoff
   and volume. In the chiral channel, control the quotient of near-zero spectral expectations in the
   improved mass-matching formula, determine the massive sector ratio
   to the needed precision, and control zero-mode concentration in the
   actual dynamical integral.
4. Prove Cauchy estimates for renormalized correlation distributions
   and their composite/current insertions, then construct an
   infinite-volume state with positivity and spacetime symmetry.
5. Pass the lattice supersymmetry identity to the limit, including
   all collision terms. Construct the integrated supercharges, their
   common domain and their anticommutators. Establish an unbroken
   supersymmetric vacuum if that is included in the target theorem.

No inspected result establishes all five tasks. No new contradiction
in the latest sector-normalization argument was identified by this
reading audit.

## Primary sources opened in this audit

- Hiroshi Suzuki, [arXiv:1202.2598v3](https://arxiv.org/html/1202.2598v3),
  especially the abstract, section 4, Appendix A and Note added in proof.
- Mitsuhiro Kato, Makoto Sakamoto and Hiroto So,
  [arXiv:0810.2360](https://arxiv.org/abs/0810.2360).
- Nathaniel Craig, [arXiv:2610.09093](https://arxiv.org/abs/2610.09093).
- Edward Witten, [arXiv:2611.05051](https://arxiv.org/abs/2611.05051).
- Yang–Mills group, [results and assessments](https://github.com/yang-mills-group/YM),
  current README with the 10 November assessment and later submissions
  still under assessment. This confirms published scope; it is not an
  independent verification of the complete formal proof.
