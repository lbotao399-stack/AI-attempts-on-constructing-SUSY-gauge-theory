# Exact kinetic conditions at one common vanishing sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

[The independent decision on #1611, §3](../../mass_gap_d01_vanishing_sea_mass_20261229/PEER_SCOPE.md)
asks for compatibility of a sharp comparison with the other
trajectory conditions. For the C16 row one can retain both
kinetic readings **exactly** at the price of a change in the
bare inverse gauge coupling. The local Ward mass obeys the
physical residual condition at both distances. This is an
additional trajectory, distinct at finite spacing from both
the reference and the fixed-coupling trajectory of #1611.
It requires no change in what either earlier packet proved.

## Result and proof order

Assume the cited overlap estimates and their November inputs.
Take the four antiperiodic seams, equal sides and the single
full adjoint Majorana of [Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
At a given selected cutoff use its positive bare mass
$m=a\rho$ for **every** included period. On each terminal
plateau, $n$ denotes the depth of the original fixed-ratio
calculation. At the same spacing and period,
$$
 \begin{gathered}
 \left|\beta_{\rm bare}(m)-\beta_{\rm bare}(0)\right|
                     \le C(1+n)^2\rho^2,\qquad
 \frac{G_{q_g}(-\log\langle\Psi_H,\mathcal H_0\rangle-S_{\rm loop}-I_0)}{G_{q_g}(S_{\rm cl})}=x_*,\qquad W^\chi_{q_f}=0,\\
 |\mu_0(m)/a_0^1|\le C(1+n)\rho,\qquad
 |\mathfrak m(m)/a|\le E_N\rho\longrightarrow0 .
 \end{gathered}
$$
Here the gauge reading is the original integrated Hessian
of [Fit (1)](fit.md). For every $\epsilon>0$,
$E_N\le C_{\epsilon,d}\exp(C_{\epsilon,d}N^\epsilon)$
in the increasing-schedule depth $N$. Use the uncut
distributions and sharp comparison of [Selection §§1–3](selection.md)
on this same refitted law.

1. [Fit (2)–(5)](fit.md) inverts the period-dependent
   analytic mass coordinate of [Refit](../overlap_charged_refit_dec25.md).
   The logarithm of the ratio of two mass units costs only
   a linear factor in the depth. The two kinetic equations
   and the prescribed bare mass are simultaneous.
2. [Division (1)–(4)](division.md) matches the two auxiliary
   calculations at the new bare end. The numerical vacuum
   factors are removed **separately** before comparison.
3. [Response (1)–(4)](response.md) bounds the variation of
   short gauge averages on the real target interval. A
   direct complex bound could lose more than the gain in
   the refit. The real derivative costs only a polynomial.
4. [Ward (1)–(2)](ward.md) transports the determinant
   margin and controls the original quotient. The argument
   uses the fixed smooth weight of #1611 throughout.
5. [Selection (1)–(3)](selection.md) applies the positive
   paired estimate to the **new** law, with its actual
   waves and all independent heights. Only the uncut
   distribution uses continuity from the reference.
   The limiting prescription takes the cutoff first.

The signed scalar and the Ward residual tend to zero.
Exact equality of the local Ward quotient to zero at
positive mass is outside this result. [Spin §5](../../../milestones/overlap_spin_1_12.md)
records the exact reference solution. The admissibility
of a residual solution for all common gates under
[B08 §§3–4](../../../milestones/B08_refinement_1_1.md)
is a separate scope question. The exact-zero-mass sharp
comparison, all chiral and supersymmetry insertions on
this additional trajectory, and a simultaneous change of
the other assessed records are not established here.
No grade or change of criterion.

## One effective calibration for a smooth weight

The [second review of #1611](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1611#issuecomment-8188422649)
asks how to use the same weight on all the families.
[Weight](weight.md) permits fixing a single smooth weight
before choosing the physical target. Each mesh admits an
effectively enumerable finite set of rational restrictions.
[Calibration](calibration.md) applies the original cubature
to every item simultaneously, including the finite
admission tests. [Tube](tube.md) gives a different
quantitative domain containing the entire required
positive interval at both distances. This applies also
to #1611 without changing its bare coupling. The old
parabolic test remains a separate choice. The new weight
is an explicit additional B08.1 prescription allowed in
Spin §5. No ledger statement is substituted here.

[The first independent review](review.md) covers the
kinetic estimates through commit
**a3b40098f5fe5628789e63ca26cf0319fde3dffe**.
The [additional technical review](weight-review.md) covers
the weight, calibration, tube and finite checks at
**c1b9afed28feb1172b30f2449b8bb8c0ef3f409a**.
After preparation of the construction the reviewer also
suggested a related interpolation and finite-prefix
calibration. Both reports are same-family AI checks.
The second report details the conceptual overlap.
No independent discovery or cross-family assessment is inferred.

## Reproduction

From this directory, with Python 3.13 and the pinned
Lean 4.19.0 project dependencies built, run

~~~sh
python3 -I -B -W error verify_inputs.py
python3 -I -B -W error check_fit.py
python3 -I -B -W error check_weight.py
here="$PWD"
cd ../../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$here" "$here/Kinetic.lean"
~~~

[The source check](verify_inputs.py) compares the external
proof files with the declared Git input.
[The rational checks](check_fit.py) make 80,068 assertions
on finite fixtures. They include 108 refits at three
different periods, a common bare end, endpoint derivatives
through degree 48, different extensive scalar factors and
11,664 six-entry perturbations of both determinant signs.
The maps used in the refit test are explicit scalar examples.
[The additional 4,431 assertions](check_weight.py) test
the interpolation, finite sign tails, calibration budgets,
complex polynomial identity and determinant estimates.
[The Lean file](Kinetic.lean) checks nine real scalar
implications, including existence and uniqueness for a
positive contractive map on the fitted interval.
Its reports use only propositional extensionality, classical
choice and the quotient construction. The analytic,
multiscale and physical statements are written proofs.
