# Constructing SUSY with a certified nonzero error

The current goal permits finite-range kernels and approximate stationary
solutions. The approximation must come with a bound for its actual Ward
defect, including the terms it leaves uncancelled. This note records what
is now computable, the construction to which each bound applies, and the
remaining estimates needed for a quantum continuum theory.

All physical fields, Clifford matrices, color pairings and Gaussian
precisions retain their existing conventions. Coefficient norms are
auxiliary estimates; they do not change the action normalization.

## 1. Results and their domains

| Construction | Certified result | Additional input still needed |
|---|---|---|
| The completed fourth-degree filtered action | Finite-range truncation has explicit Ward bounds per lattice volume; positive finite formulas evaluate exponential tails in dimensions 4, 8 and 12. | Numerical envelopes for a selected global kernel; the Cartan existence proof alone does not supply them. |
| An explicit finite Wilson current contact | The full link functional is exactly gauge invariant. Its quartic term and variation under the displayed finite plaquette charge have finite, completely enumerated tensors. | The other vertices and transformations of a complete finite-range candidate, combined before measuring its full defect. |
| The joint stationary block | Any differentiable approximate lift satisfies the exact action residual identity. The BV extension retains antifield dependence and all unblocked ghost pairs. | General nonconstant BV estimates and a local, gauge-compatible implementation. |
| The actual constant SU(2) joint-block sector | One Picard step has an explicit polynomial error bound for every field in the stated norm ball, with no unknown localization constant. | Control outside that field region and of nonconstant modes. |
| A specified nonconstant joint-block lift | A transverse sharp Fourier-band lift has a complete residual/response identity and normalized classical Ward bound $1/1229312$ on its stated coefficient-norm ball, uniformly in the periods. | A local gauge-compatible prescription, general BV data and comparison to the exact stationary action. |
| Full-mode physical stationary iteration | All Craig aliases are retained; contraction is below $1/3$. Field, tangent-response and stationary-action errors have explicit geometric bounds, uniform in periods and finite Grassmann algebras. | General BV data, large-field control and a local implementation; the physical gauge-fixing Ward term remains. |
| Finite computation of the actual smooth stationary block | Certified Craig multipliers, rational momentum enclosures, finite nonlinear products and all omitted aliases give a terminating field/action algorithm. The generic response accuracy schedule holds on the stated smaller coarse ball; full residual and directional response certificates remain available on the original ball. | General BV responses, large fields and a spatially local, gauge-compatible implementation; finite Fourier truncation does not supply these properties. |
| Normalized quantum expectations | The exact Ward identity and a sufficient uniform insertion criterion include measure and boundary contributions. | Those insertion and boundary bounds along a specified continuum trajectory, and existence of the limiting correlations. |
| The actual reduced quantum Gaussian block | Cutting the fine integral at radius 8 has complete physical-action coefficient error at most $2\,10^{-10}$, uniformly for $s\ge1$ and coarse gauge norm at most 1. Quadratic insertion, body-force and one normalized SUSY boundary estimate are included. | Retained-domain quadrature, BV source coefficients and derivatives, and nonconstant quantum modes. |
| The reduced SYM integral with only its bosonic coefficient perturbed | Its partition ratio, a genuine nonzero SUSY Ward response and a global bounded-observable error are exactly computed. | Transfer to a four-dimensional changed measure; this is not the approximate stationary coarse action. |
| Full massless-measure numerical sources | Residuals of the uniformly gapped fine operator give absolute Pfaffian and bordered-source errors through physical kernels, then normalized errors using a positive partition lower bound. | Certified full residuals and gauge quadrature errors; the theorem does not evaluate the Haar integral or prove a continuum Ward limit. |
| Separated curvature insertions with positive chiral mass sources | In the actual sourced probability, a rank-$\le C N^3$ covariance has current error at most $C N^4a e^{-\eta d/(2a)}$. A doubled Pfaffian retains saturated kernels when a site floor is removed, adding at most $N^{-N^4}e^{C'N^4}$. | The retained signed integral, the complete Ward hierarchy, contacts as the separation vanishes, and continuum reconstruction. |
| Nonzero quantum Fourier modes on a specified curved background | Exact gauge/ghost/Majorana determinants and the quartic logarithm give a rationally certified infinite-mode higher-order remainder and cutoff tail. | General backgrounds, higher loops and full fluctuating-measure control; the finite marginal counterterm is a separate matching question. |

These rows concern different approximations. Their numerical constants
cannot be added as if they described one common action.

## 2. The error of solving the stationary equation approximately

The existing joint block uses fine fields $\phi$, coarse fields $v$,
the fixed averaging operator $B$, and the Gaussian $G(v-B\phi)$.
For a chosen approximate lift $\widetilde\phi(v)$, its Euler residual is
$$
e=S'(\widetilde\phi)-B^TG'(v-B\widetilde\phi).
$$
The associated action and transformation obey the exact identity
$$
\begin{aligned}
\widetilde S(v)
 &=S(\widetilde\phi(v))+G(v-B\widetilde\phi(v)),\\
\widetilde\delta v&=B\,\delta\phi(\widetilde\phi),\\
\widetilde\delta\widetilde S
 &=\left.\delta S\right|_{\widetilde\phi}
   +\left\langle e,\,
      (\mathrm d\widetilde\phi)B\,\delta\phi-\delta\phi\right\rangle .
\end{aligned}
$$
Thus the approximation can be certified from its own residual and
tangent response, without evaluating an unknown exact coarse charge.
If the fine regulator itself breaks the symmetry, its first term remains.
The proof and the fully graded BV extension are in
[stationary_residual_control.md](stationary_residual_control.md).

In the existing constant physical sector, write the coarse fields as
$A,\chi$, and use the existing Yang--Mills force $E_g$, current $j$
and Dirac coupling $d(A)$. A single explicit step is
$$
\widetilde A=A-\frac{E_g(A)+j(\chi)}6,\qquad
\widetilde\psi=\chi-\frac12d(A)\chi .
$$
The coefficients 6 and 2 are the original block precisions. Summing the
absolute exterior coefficients over direction, color and spin components, as applicable, the
proof gives, for every constant field with both field norms at most
$1/20$,
$$
\frac{g^2\|\widetilde\delta\widetilde S\|}
 {|\Lambda|\,\|\xi\|}
\le
\frac{9567754578902252201}
 {15288238080000000000000000}
<\frac1{10^6}.
$$
Here $\xi$ is the existing odd SUSY parameter, and $|\Lambda|$ is
the number of sites. The norm is a coefficient norm, not a probability
distribution for fermions. The bound covers every finite Grassmann
algebra; the code's nonzero sample tests are separate exact evaluations.
The small-field hypothesis is essential and is not a continuum-scaling
statement.

The BV identity has terms both linear and quadratic in the residual.
Its exact non-Abelian replay includes a lift depending on antifields and
unblocked ghosts. Omitting either the quadratic term or the retained
ghost contribution gives a nonzero discrepancy.

### Nonconstant data with every omitted mode retained

[nonconstant_band_control.md](nonconstant_band_control.md) uses the actual
smooth averaging operator of the joint block. On Fourier modes
$|k|_1\le\Omega\le4/13$, its multiplier has real part at least $7/8$.
Inverting it on the retained band therefore has norm at most $8/7$,
independently of the periods. The lift is defined on all coarse data;
on retained data the entire Gaussian first derivative vanishes. Nonlinear
fine modes up to $3\Omega$ remain in the Euler residual.

For transverse retained data whose gauge and gluino total Fourier/exterior
coefficient norms are each at most $1/32$, the exact response pairing gives
$$
\frac{g^2\|\widetilde\delta\widetilde S\|}
 {|\Lambda|\langle T_0,T_0\rangle\|\xi\|}
\le\frac12\left(\frac87\right)^4\left(\frac1{32}\right)^4
=\frac1{1229312}<\frac1{10^6}.
$$
The displayed color metric is the existing one. The bound holds in every
finite Grassmann algebra. An explicit two-wave non-Abelian configuration
has nonzero normalized coefficient $-1/400000000$; projecting its Euler
equation before forming the response pairing incorrectly returns zero.
This is a nonlocal sharp-band approximation with a proved action defect,
not a comparison estimate to the stationary solution or a locally
gauge-covariant compact-link construction. The transverse condition removes
the explicitly retained physical gauge-fixing variation.

### Convergence to the actual stationary field

The stronger [all-mode stationary theorem](nonconstant_stationary_control.md)
now compares a solver directly with the actual physical stationary field.
The norm is the Fourier/exterior coefficient sum, with weight $1+|p|_2$
for fine fields. For $\|v\|_0\le1/1228800$ and fine norm ball $1/2560$,
the unchanged Craig block satisfies
$$
\sum_{l\in\mathbb Z^4}|\widehat\rho(k+2\pi l)|\le1,
\qquad
\|H_0^{-1}\|_{0\to1}\le40.
$$
The full stationary iteration therefore obeys
$$
\|\phi_n-\phi(v)\|_1\le\frac3{10240}3^{-n},\qquad
\frac{g^2\|S_n-S_{\rm lat}\|}
{|\Lambda|\langle T_0,T_0\rangle}
\le\frac9{26214400}9^{-n}.
$$
A finite nonconstant candidate has a provably nonzero omitted block alias;
its full residual still certifies field error below $10^{-6}$. The proof
retains the Feynman gauge-fixing variation. It supplies a physical
stationary-action comparison, without claiming a full BV response bound.

## 3. Spatial range and field order are independent tolerances

The completed filtered construction cancels the quadratic, cubic and
quartic Ward tensors exactly before spatial truncation.
[finite_range_error_bounds.md](finite_range_error_bounds.md) defines
weighted coefficient norms using the largest pairwise distance of a
vertex's sites. This choice survives a change of anchor when a field
variation is inserted.

Deleting vertices of diameter greater than an integer $R$ gives an
explicit exponential bound for the first three Ward tensors, uniform in
the periodic lattice volume. The calculation also retains
$$
\delta_1 S_4+\delta_2 S_3,\qquad \delta_2 S_4.
$$
They have field degrees five and six. Increasing the spatial radius
does not cancel them. A full polynomial error tolerance must include
their displayed coefficient bounds.

For a candidate specified by finite coefficient arrays, there is a
second practical certificate: compute all Ward insertions, combine
their ordered Grassmann coefficients and take the absolute coefficient
sum. This produces a volume-uniform bound without comparison to an
unspecified Cartan-selected kernel.

The concrete [finite contact](finite_range_contact.md) exercises this
method in the actual four-dimensional SU(2) spin/color algebra. It has
822 quartic monomials and 60,192 quartic Ward-increment coefficients. Its
Wilson transports preserve gauge invariance exactly. Its increment is
computed under the displayed finite plaquette charge, which is not
identified with the filtered construction's original free charge.
It retains the existing four-gluino matching second derivative $40/3$
times the original color factor. These facts certify one interaction,
not the full finite-range theory.

## 4. From a classical certificate to a quantum Ward bound

The full action variation alone is insufficient. With the existing
finite-dimensional Haar--Berezin integral,
[quantum_ward_control.md](quantum_ward_control.md) derives
$$
\langle\delta O\rangle
=\langle O(\delta S-\mathcal J_\delta)\rangle
 +\frac{\mathcal B(O)}{Z}.
$$
Here $\mathcal J_\delta$ is the measure divergence and
$\mathcal B(O)$ the outward integration-domain flux. The latter needs
attention on an admissibility domain. The note states the sufficient
bound after Berezin integration, so it does not mistake a Grassmann
coefficient norm for a probability norm.

A completely evaluated Gaussian diagnostic has a breaking coefficient
$m^3$, normalization satisfying
$$
\pi\le Z^2=\frac{2\pi}{1+m}\le2\pi
\quad(0<m\le1),
$$
but a Ward expectation
$$
-\frac{\xi}{1+m}\longrightarrow-\xi .
$$
This does not prove amplification in SYM. It proves that positive
normalization and a small bare coefficient cannot replace a bound on
the normalized inserted correlation.

## 5. Actual normalized quantum estimates in the reduced sector

The following two results concern different, explicitly identified
integrals. Both retain the original physical parameter $s=|\Lambda|/g^2$.

For the exact Gaussian pushforward, $W$ is the physical effective action
at zero BV sources and $W_R$ uses only fine gauge fields $\|A\|\le R$.
The original Gaussian has precisions 6 and 2. The exact massive Pfaffian,
a Jensen lower bound on its body density, and finite positive gamma tails
give
$$
s\ge1,\quad\|v_A\|\le1,\quad R=8
\quad\Longrightarrow\quad
\|W_R-W\|_1\le2\,10^{-10}.
$$
Here the norm sums all physical coefficients in the twelve coarse gluino
generators, including the body. Berezin integration produces a bounded
Schur matrix; its finite Grassmann exponential and logarithm give all
fermion orders through degree twelve. The same calculation gives the
quadratic-insertion and body-force errors at most $2\,10^{-49}$, and the
specified normalized SUSY boundary coefficient at most $9\,10^{-50}$.
The cutoff Ward identity keeps the variation of the Gaussian at fixed
coarse fields. These bounds concern the discarded domain; they do not
compute the retained integral or its quadrature error.
[Proof and rational certificate](reduced_quantum_error.md)

For the unblocked reduced SYM matrix integral, change only the bosonic
coefficient from $s$ to $s(1+\epsilon)$, keeping the fermion coefficient $s$.
The exact polynomial Ward trace is
$$
\sum_{\alpha}[\xi_\alpha]\delta_\alpha
 \left[\sum_{\mu<\nu,a}F_{\mu\nu}^{a}
                   (\gamma_\mu\gamma_\nu\psi^{a})_\alpha\right]
=4\sum_{\mu<\nu,a}(F_{\mu\nu}^{a})^2
  +3\psi^TCd(A)\psi.
$$
The parameter component is ordered after the physical gluinos. Exact
Berezin and gauge integration, for $s>0$ and $\epsilon>-1$, give
$$
\frac{Z(s,\epsilon)}{Z(s,0)}=(1+\epsilon)^{-9/2},\qquad
\left\langle\sum_{\alpha}[\xi_\alpha]\delta_\alpha O_\alpha
\right\rangle_\epsilon
=\frac{36}{s(1+\epsilon)}-\frac{36}{s}
=-\frac{36\epsilon}{s(1+\epsilon)}.
$$
Here $O_\alpha$ is the insertion displayed in the preceding equation.
This genuinely breaks SUSY; changing both coefficients together instead
gives zero. The traced polynomial is combined before the bosonic integral,
so its integrability follows without assuming away a flat-direction
boundary. Separately, for any bounded bosonic observable $O$,
$$
|\epsilon|\le\frac1{100}
\quad\Longrightarrow\quad
|\langle O\rangle_\epsilon-\langle O\rangle_0|
<\frac{\|O\|_\infty}{46}\quad(O\ne0).
$$
The zero observable has zero error. This transfer bound is uniform for
every $s>0$ and every reduced gauge field; the Ward response itself retains
its explicit factor $1/s$. Neither statement adds nonconstant virtual
modes or gives a bound for the stationary coarse action.
[Full expansion and exact replay](reduced_ward_response.md)

## 6. Four-dimensional numerical and one-loop errors

The new [quantum solver certificate](quantum_solver_certificates.md)
controls the actual four-dimensional finite-cutoff source formulas from
full solve residuals. It uses the gapped auxiliary inverse, the bordered
Pfaffian at physical zero modes, and separate certified errors for the
partition and source numerator. It does not use a physical massless
Dirac gap. Auxiliary heat and solve tolerances $N^{-N^4}$ suffice for
each fixed finite source list under the stated extensive normalization
envelope; this is a sufficient, potentially expensive accuracy schedule.

The [nonzero-mode one-loop certificate](nonconstant_quantum_control.md)
integrates nonconstant virtual modes on a fixed noncommuting curved
background. It removes exactly the quartic Taylor term and bounds the
higher-order remainder over all remaining modes. This is a perturbative
background calculation, distinct from a normalized nonperturbative
supercurrent expectation.

## 7. Which continuum-existence results have actually been inherited

[ym_transfer_interfaces.md](ym_transfer_interfaces.md) updates the audit
with Craig's 15 November account of the broader gauge–fermion continuum
construction. Craig's Proposition 11.1 already applies to the adjoint
overlap measure. The public working-group overview separately lists QCD
and chiralSU5 packages for future release. Generic gauge–fermion
existence should be imported after matching field content, regulator,
massless source hierarchy and renormalized trajectory; the independently
new target is the normalized supersymmetry Ward limit.

[ym_inheritance.md](ym_inheritance.md) checks the primary Craig/Witten
inputs, the October 2026 pure-Wilson-gauge continuum construction, and
the Yang–Mills working group's November assessment. The current project
uses reconstruction and fermion-measure results. It has not transferred
the new pure-gauge continuum theorem to its different gauge law with a
dynamical adjoint Majorana gluino.

The existing heat traces already give an exact necessary distinction:
$$
4(-2)\left(-\frac{11}{12}\right)=\frac{22}{3},\qquad
4(-2)\left(-\frac34\right)=6.
$$
The gluino changes the marginal logarithmic gauge counterterm. A transfer
therefore needs estimates for the changed coupled measure and the
renormalized inserted observables, followed by the appropriate continuum
hierarchy and reconstruction. This audit identifies those obligations;
it does not claim an independent replay of the external Lean proof or a
matter-coupled extension of it.

## 8. Finite stationary computation and sourced quantum errors

The [finite stationary construction](stationary_ward_convergence.md) removes
the infinite-inverse oracle in the earlier Picard theorem. The actual Craig
bump is enclosed by rational quadrature, including its normalization
denominator. Pi, all retained Fourier multipliers and all omitted block
aliases have separate error bounds. An explicit Galerkin estimate, a
coefficient perturbation bound and a geometric iteration bound give a
terminating accuracy schedule. Freezing that schedule before varying the
coarse data preserves the differentiable map required in the Ward identity.
The response proof states its smaller uniform coarse domain explicitly.
The two-step nonconstant non-Abelian replay checks an actual nonzero omitted
alias and retains the cubic gauge and quadratic gluino terms.

The [sourced curvature theorem](curvature_source_control.md) controls the
separated physical covariance in the gauge law changed by the original
nonnegative chiral mass sources. Its inverse-determinant moment is proved
with that law's own partition function. A doubled finite Pfaffian formula
extends every fixed ordered source coefficient through a remaining kernel.
The positive site floor is removed from the unnormalized polynomial before
normalization is compared. This yields

$$
C_{f,h,\ell,K}N^4a e^{-\eta d/(2a)}
  +N^{-N^4}e^{C_{K,F}N^4},\qquad a=\ell/N,
$$

for the complete separated curvature coefficient, including saturated
sectors, on the stated logarithmic bare-coupling trajectories. The retained
operator has rank at most $C_{d,\ell,K}N^3$ and is evaluated in the actual
sourced law with the displayed site floor. This is a controlled reduction;
it does not evaluate the retained gauge integral or prove its Ward limit.

The [canonical scope review](../coordination/reviews/pr1-finite-source-errors.md)
compares these results with the existing route-specific milestone criteria.
They supply supporting evidence without closing a new canonical milestone.
The historical [13-item execution checklist](construction_scorecard.md) is
retained only as an internal task record, not a competing scientific ledger.

## 9. The implementation target

A nonconstant implementation should report the approximation it actually
uses, its full Euler or Ward residual, the tangent-response bound, and
the fields or observables on which the estimate holds. A Fourier solver
must bound omitted modes as well as the projected equation: nonlinear
products and block tails can contribute outside the retained modes.
For a BV certificate the coarse list includes every retained canonical
ghost pair, with an explicitly justified volume weighting.

The specified transverse band construction now supplies full nonconstant
residual and response bounds on its stated region. Extending it to a
local gauge-compatible approximation and general BV fields remains a
separate task. The quantum results above replace the earlier criterion-only
status in the reduced sector. The four-dimensional bottleneck is to bound
normalized insertions, the Jacobian and boundary terms with nonconstant
virtual modes along a specified renormalization trajectory. Neither task
is supplied by shrinking a constant-field test ball or relabeling a
twelve-mode integral as a four-dimensional measure.

All controlled-error replay programs are integrated in the complete
76-program [verify.py](../verify.py). The
[verification receipt](interacting_certificate.json) records the executed
73-program snapshot, two new programs, the updated time-slab program and the
subsequently integrated twisted-box program. Their exact 76-program union,
source hashes, output and limitations are recorded; coordination checks are
separate from scientific checks.
