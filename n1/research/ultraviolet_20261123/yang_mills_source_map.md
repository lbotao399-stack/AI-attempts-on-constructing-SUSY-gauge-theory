# Pure Yang–Mills construction: source map for the next SYM step

Research date: 2026-11-23. No full Lean build or independent audit was performed here. The overview and unit pages are explicitly AI-written informalizations checked against source in limited rounds; the exact formal statements and independent assessment retain their distinct roles.

## Released scope

Official results repository: https://github.com/yang-mills-group/YM

The committee's November 10 assessment of the October 28 submission reports a relativistic Wightman theory constructed from four-dimensional Wilson lattices for every compact matrix gauge group with simple nonabelian Lie algebra. It does not establish a mass gap or a unique infinite-volume limit.

Public theorem: `YangMills.jointExistence`; fuller theorem: `YangMills.constructed`. One Wilson family is fixed first. The entire cutoff sequence converges at each admissible fixed physical volume. For every increasing volume sequence, one subsequence gives a mixed infinite-volume hierarchy. Phase decomposition then gives relativistic theories, with vacuum uniqueness inside each phase. A phase need not itself be identified as a limit of finite lattices.

Exact statement and roadmap:
https://mgubi.org/yang-mills-informalization/summary.html

## The central multiscale task

Source unit:
https://mgubi.org/yang-mills-informalization/outline/units/III-10.html

The density undergoes exact gauge-covariant blocking. Small-field fluctuations are integrated around a local analytic stationary branch; large-field sectors remain in the integration. The one-step input includes regular activity norm at most `beta_F^(-11/10)`, forced activity norm at most `exp[-M^(1/5)]`, and actual coupling in `[beta_F/2, 2 beta_F]`, where

`M = exp[(log log beta_F)^2]`, `t = beta_F^(-1/2) M`.

The deterministic energy-per-seed estimate (Proposition III.10.1) controls every consistent seed collection in a specified tree gauge and compatible background tube. The sector bound (Proposition III.10.2) is

`|packet| <= exp[(C bill^5 - beta mu t^2) number_of_seeds]`.

Here `mu>0`, `bill=1+B+(log beta_F)^2`, `B=ceil[(log x)^2]`. Because `beta mu t^2 >= (mu/2) exp[2(log log beta_F)^2]`, this dominates the stated combinatorial cost for sufficiently large reference coupling. Rooted sums of activities obey a Kotecký–Preiss bound with total `beta_F^r`, `-1/2<r<0`.

### Exact formal target

https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean

Namespace `YM.ConnectedActivityE6.Target`; theorem `issue`. The theorem accepts `Works`, `Intake`, and `Stamp`, then supplies `GrantBodies` and `Invoices`. Its quantifier order preserves constants before block size where required and constants uniform in volume. The source was opened and the theorem/nearby definitions inspected.

This is a precise place where a joint gauge–adjoint-Majorana extension is needed. Fermionic Gaussian integration, its Pfaffian, all mixed activities, and mass tuning must fit an analogous volume-uniform induction. A bosonic theorem does not acquire these hypotheses by replacing its one-loop coefficient.

## What asymptotic freedom contributes

https://mgubi.org/yang-mills-informalization/outline/units/III-9.html

Levels run from coarse `0` to fine `N`. The same prescribed effective coupling is reached at level zero. The exact blocking representation supplies

`|beta_(m+1) - beta_m - kappa_G log L_m| <= omega_(J_(m+1))`.

The schedule requires `omega_J / log L_m <= J^(-2)`, `J -> infinity`, and `log L_m / log(1/a_m) -> 0`. Consequently, for every positive `epsilon`, all sufficiently fine levels obey

`|beta_(N,p,m) - [bar_beta + kappa_G log(1/a_m)]| <= epsilon log(1/a_m)`

uniformly in the final cutoff `N>=m` and volume `p`. Slowly growing block ratios make the bounded one-loop mismatch negligible relative to total logarithmic scale. The theorem does not supply a bounded remainder or a two-loop beta function.

Primary representation and exact proof of this last summation:

- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean : `History.Transfer`, `History.Running`, `History.Selected`; the comments explicitly restrict beta-function interpretations to `Running`.
- https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Shoot/Race.lean : `YM.RG.Shoot.trajectory`, `Recipe.races`.

Both source files were inspected.

### Normalization for the brief lecture

https://mgubi.org/yang-mills-informalization/outline/units/VII-5.html

The source convention uses `-Re tr(XY)/m` on the Lie algebra. In the defining representation of `SU(N)`, its adjoint Casimir is `2 N^2`; its Wilson coefficient is the usual `2N/g^2`. Therefore for pure `SU(2)` the proved limit is

`lim beta(a)/log(1/a) = 11/(3 pi^2)`, with `beta=4/g^2`.

Equivalently `lim [1/g(a)^2]/log(1/a)=11/(12 pi^2)`. The logarithm uses the construction's fixed physical reference scale. `YM.Pert.Asymptotics.zeroUp_bound` and `comparison` establish the leading logarithmic consequences of the constructed running bound.

For comparison only, the conventional one-loop N=1 SU(2) coefficient is `6`, giving the candidate Wilson slope `3/pi^2`. This is not a proved SYM trajectory. It differs from the bosonic coefficient `22/3` because of the adjoint Majorana contribution.

## Existence requires convergence beyond the coupling

https://mgubi.org/yang-mills-informalization/outline/units/III-12.html

Proposition III.12.1 bounds all separated correlation kernels and fixed lists of lattice differences, uniformly in volume. Proposition III.12.7 (`Rising.cinema`) gives the fixed-volume Cauchy property assuming the specified common construction, fixed-level convergence, transfer stability, and remainder bounds. At a fixed intermediate level `j`, normalized Haar integrals converge. The discarded observable tail is bounded by `2 F0 exp[-B_j/64]`, uniformly in final cutoff, with `B_j -> infinity`. First choose `j` to control this error; then increase both cutoffs to compare their fixed-level data. This is a genuine Cauchy argument, beyond a perturbative coupling computation.

## Removing volume and restoring spacetime symmetry

https://mgubi.org/yang-mills-informalization/outline/units/IV-1.html

Reflection positivity supplies chessboard estimates. A positive transfer-kernel representation and complex interpolation give volume-uniform equicontinuity. Arzelà–Ascoli and diagonal extraction yield a common infinite-volume subsequence for every degree and correlation order. Translation invariance, lattice point-group symmetry and reflection positivity pass to this limit. Difference bounds identify smooth kernels away from collisions. Continuous rotations require a separate argument.

Key named results: `Org.Arrives.serves` (smooth limit); `Order.assembles` (Euclidean-positive hierarchy); `crops` (raw extraction). The unit's preliminary extraction refines both cutoff and volume; the full fixed-volume Cauchy theorem removes the cutoff refinement in the final theorem.

https://mgubi.org/yang-mills-informalization/outline/units/VI-1.html

Lattice integration by parts, controlled continuum errors, and comparison with free Maxwell fields produce a normalized conserved stress tensor and translation/rotation Ward identities. The infinitesimal rotations integrate to a continuous rotation action. Reflection-positive reconstruction then produces the Hilbert space; analytic continuation supplies Lorentz covariance, positive energy and locality. A commutative algebra of zero-energy observables produces the phase decomposition.

## Identifying a nonfree continuum theory

https://mgubi.org/yang-mills-informalization/outline/units/VII-2.html

The centered stress-tensor trace two-point function satisfies

`lim_(r->0+) r^8 log(1/r)^2 <Tr T(-r e4/2) Tr T(r e4/2)>_connected = 3 dim(g)/pi^4`.

For `SU(2)` this is `9/pi^4`. The trace's running coefficient and free curvature-squared two-point function fix the constant. This excludes the specified finite Wick profiles. The result should not be broadened to every generalized-free or Gaussian composite possibility. Operator product expansion bounds and comparison with free Maxwell fields further identify the local operator content.

## Reading cautions

- The existence proof includes exact integration and estimates, not a resummation asserted from a formal series.
- Its infrared construction uses volume-uniform bounds and compactness, not weak coupling at arbitrarily large physical scales.
- No mass gap, unique infinite-volume state, scheme-independent all-order running, or perturbative matching of every operator-product coefficient is claimed.
- Extending scalar positivity/chessboard estimates to the joint fermionic theory requires the appropriate graded framework; an absolute Pfaffian substitution changes the theory.
- No full independent verification of the released Lean development was performed in this session.
