# Technical reviews of the two physical overlap integrations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
24 December 2026 UTC. Input main
**0f9834ae9be77de7cd29a3cc454da17e435f664d**.
Signed decisions transcribed by OpenAI Codex GPT-6 /root.
Both reviewers are distinct internal AI reviewers of the same
model family. No external human review or formal verification.
The checks are finite. See the [combined result](overlap_full_activities_step_dec24.md).

## 1. OpenAI Codex GPT-6 /root/heat_audit

**PASS** for [target](overlap_full_activities_target_dec24.md),
[domain](overlap_full_activities_domain_dec24.md) and
[reserve](overlap_full_activities_reserve_dec24.md)
at **7ed1dc06aaa91825e2ccaa1c63b22d3d5fcd1c90**,
**6b33f49d0359be7db8f0dcb3bd1da207d6ff35a5** and
**3428f9d51356f1339a82298a2dd68007ccea7887**
after clarification **798a7cdf57bd61d9090afbf59bbb0cadfb0a99ae**.
Polynomial tails are unweighted. Choose the polynomial degree
before choosing the support exponent. Verified source pins,
joining, Haar normalization, independent-face positivity
and Schur residuals. Controls included 1,099 graphs, 66,429
ordered tuples, 972 cell evaluations per reserve, 39,366
plaquette differentials and twelve rational Schur calculations.

**PASS** for [lift](overlap_full_activities_lift_dec24.md)
at **f99005f67123760b5e146a5c3765900cc9358008**.
Checked the local smooth extensions and inverse order,
the source signs and $1/156$ on the original support.
The free outgoing margins are $1/168$ and $1/1008$.
The global inequality applies to the corrected reference
with exact compensation. Controls included 114 C04
assertions, 3,888 first-output checks, 48 second-output
comparisons and 19,208 cube-overlap counts.

**PASS** for [integral](overlap_full_activities_integral_dec24.md)
at **4038381d36b450d447eb3805aff36de5e654b2ac**
using the join through **fde649570412588dc603b525f555657b1546bb18**,
subject to the displayed threshold, smallness and parameter tests.
Checked mandatory and optional terms, omissions, smooth
extensions, Gaussian derivative absorption and support
weights. Controls covered 48,500 price splits, derivative
budgets through order 100 and 1,296 ordered quaternion jets
for each remainder type.

**PASS** for [regular](overlap_full_activities_regular_dec24.md)
at **02b4bece8e83b42ad608d8767685a006d478c3b5**
and [jets](overlap_full_activities_jets_dec24.md)
at **aac2d942b3b95e484ee57579fe3cbd6cad1a0b58**.
At the nested zero the earlier links are pure gauge and
all faces are identity. Two quotient derivatives and one
interpolation derivative fit the budget. At width nine the
difference of the kernel constants in the two representations
is $-6V_9(80\log3+\log4)$. The stationary complement is on
the compact Haar support. The torus calculation identifies
coefficients. The differentiated series gives uniformity.
Controls covered 6,642 descending paths, 48 smooth nested
quaternion quotients, 168 parity coefficients and 15,360
Gaussian exterior coefficients through four unscaled
derivatives in a tagged model.

**PASS** for [operators](overlap_full_activities_operators_dec24.md)
at **2d60647524b9ac2eb9a3da4aa20ad581aacb0277** and
[mass](overlap_full_activities_mass_dec24.md)
at **03c5c807ae692322dbbf1d2a0f388720203e28e6** with
the correction verified at **033109d517dc32937917c8d3d35ec6fb6068af80**.
The readings and remainder jointly retain finite-volume
dependence. Verified 441 clover entries, both inverse
identities, 256 Clifford traces, 20 antiperiodic momentum
grids, 5,384 short-chain winding cancellations and four
width-three single-mark Bloch curvature tests. Constant
conjugation removes the scalar first derivative and cubic
drift. The periodic variance carries $c_b+1/b$.
The single-link sum $\gamma_\mu T_i/(2b^3)$ and
$\sum_{i\ \mathrm{axes}}T_i^\dagger T_i=8\,1$
give the strict lower bound on the full twelve-slot space.
Localizing before squaring removes a potential volume loss.
The estimate is on the retained quadratic coefficient.

**PASS** for [profiles](overlap_full_activities_profiles_dec24.md)
at **52862b61d86a480d56f9bd47d0a621a2bd9c695c**.
The denominator in (1) is $\int T_b\,d\mu_\beta$.
The ordered bridge covariance is
$-(1-Q'^TQ'/4)C_3^{-1}/3$ and its left-source sign is
positive. The translation includes the last tag exponential.
Passed 120 pairing estimates across 6,138 subsets, four exact
exterior fixtures including 56 balanced coefficients and
two vanishing bodies. All three sign or omission controls
were rejected. The positive-mass bound in integrated
variation passes to each fixed pushforward. The separate
tower maximal and square-function bounds use fixed spectral
tests and the exponent $10^{-8}/(64p)$ at moment $p$.
The full massless ordinary surplus in $Z_0$ units stays open.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.

## 2. OpenAI Codex GPT-6 /root/folded_review

**PASS** for [center](overlap_full_activities_center_dec24.md)
and [rough](overlap_full_activities_rough_dec24.md) through
**3671b24db3189684a8b7d4af979190ae78d8c341**.
Controls included 1,536 residual and deletion checks,
3,165 periodic flag checks, 135 scalar checks and
98,304 restricted quadratic mask checks.

**PASS** for [weights](overlap_full_activities_weights_dec24.md)
and [join](overlap_full_activities_join_dec24.md)
through **fde649570412588dc603b525f555657b1546bb18** after
**0ade6d5dcd756d8323d3b75ca05aa09c78de3e75**.
The checks covered 115,589 words and matchings through
eight slots, 90,031 disconnected and 57,440 interleaved.

**PASS** for [scales](overlap_full_activities_scales_dec24.md)
through **e70ca7980ca386acf0c1447a9bde341672d3717c** after
**865e92f0dc2a05a5b6092ddd9bef1a800bfb53b9**.
Used the separately reviewed integral at
**4038381d36b450d447eb3805aff36de5e654b2ac**.
The 5,095 arithmetic checks comprised two permanent
coefficient identities, five exponent inequalities per
order from 4 through 1,000 and twelve inequalities for
each of nine $P$ values. They included both source prices,
seed costs, inheritance, deletions, supports and primitive sums.

**PASS** independently for regular and jets at
**02b4bece8e83b42ad608d8767685a006d478c3b5** and
**aac2d942b3b95e484ee57579fe3cbd6cad1a0b58**.
The nonroot Haar averages precede the tagged logarithm.
The saddle coefficients are $1/2,-1/6,-1/24,1/72$.
At zero tags the quartic is half the expectation of
the square. The rooted estimate through $2l+4$ gives
$C\beta^{-2}$ after division by $t^l$ for $l\le4$.
Checked 56 count and normalization identities and 512
rational scalar saddle models with signed exterior quartics.

**PASS** for [sources](overlap_full_activities_sources_dec24.md)
through **75291b3ccf0d55c7fa68f46fda6d69af423faaa1** after
**99557252e02b9b072d9188454c2c8855a8773539**.
Both clarifications verified. Every tagging factor belongs
in the differentiated spectator. Rotate full independent
coordinate sources before smearing. The additional deviations
cost at most $2D_0 P^{-110}$ before the single derivative
factor two. Repeated field slots vanish before Wick expansion.
The joint kernel variation cancels, leaving the fine trace,
negative bilinear and negative left variation. The finite
phase uses the untwisted index input. Passed 480 transported
Ward cases and nine ordered-width contacts. Omitting the
tag variation failed in 360 cases.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.

## 3. Author replay

At **5ad1ace928eb67ccc6d2a6ecbe0249ce27bc95b0** the
[new checker](check_overlap_full_activities_dec24.py),
blob **355d13570c34997be3a718588cc1c84967414aeb**,
passed 4,386 exact assertions. This includes the full
spin and adjoint color variations, both time eigenspaces
in the transverse-zero sector, all 3,600 bridge entries,
a nontrivial charge-compatible rational coisometry, and
the pairing and parameter inequalities. A development
run used Python division on two integers in the real-part
test. The failing equality was corrected to use the
rational $1/b$, and the committed checker was rerun.
Only the two displayed spin sectors of the thermal
alias test were exercised. The analytic argument treats
the full momentum cube.

From this directory using one BLAS thread:

    python3 -I -B -W error check_overlap_full_activities_dec24.py
    python3 -I -B -W error check_overlap_joint_dec24.py
    python3 -I -B -W error check_overlap_growing_pins_dec24.py
    python3 -I -B -W error check_overlap_hard_correlations_dec24.py
    python3 -I -B -W error check_overlap_neutral_decay_dec24.py
    python3 -I -B -W error check_full_source_legendre_axial_dec07.py
    python3 -I -B -W error check_nonabelian_center_index.py

The next four counts were 37,207, 124,102, 385,942 and
672,261 respectively. The last two passed their exterior
and noncommuting center tests. On the identical supplier
files at **03c5c807ae692322dbbf1d2a0f388720203e28e6**
the following replays used scratch outputs outside Git.

    python3 -I -B -W error ../openai_november_reproduction_20261201/overlap/verify_overlap_C04.py
    python3 -I -B -W error uv20_exact_blocking_check.py --output "$testdir/uv20.json"
    python3.13 -I -B -W error continuation40/uv/check_closure_suppliers.py --output "$testdir/c13.json"

The first two used Python 3.14.3 and passed 114 assertions
including four singular backgrounds, then 4,408 identities
over 62,592 coefficient slots. The last used a Python 3.13
environment with NumPy and SymPy and passed 858 assertions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

## 4. OpenAI Codex GPT-6 /root/heat_audit, integration

**PASS** at **59ffb3ad3324b43084524436e1cc2ff77546b487**
with the correction verified at
**3ac60ad2c87a3dd7d95cd723c4f3f5592beb60da**,
[theorem](overlap_full_activities_step_dec24.md) blob
**639e1d1a9757057c8523b29757d8e6e3c79553ae**.
The checker passed 4,386 assertions. Additional budget
tests passed at orders 64, 96 and 128.
The corrected scaling estimate uses $2\cdot4+4=12$
and $4\cdot12+16=64$. An additional bounded mark
depending on $\sin(1/t)$ need not be differentiable at
zero. Extra marks are excluded from this expansion.

1. The same compact density combines both regions, all
   degrees, physical powers and extraction for the unintegrated
   massless step. The separate full critical physical
   comparison in C14.2 stays open. In a six-slot algebraic
   test with $D_m=\operatorname{diag}(m1_4,1_2)$ and
   $Q=(1_4,0)$, the retained scalar was $(1+m)^2/9$,
   the integrated vacuum $m^2$ and the integrated
   four-tag coefficient one. This shows why the former
   estimate alone cannot control the last ratio.
   The example makes no assertion about the actual
   gauge average.
2. The first image satisfies the second input's thresholds,
   derivative and field radii, support and deletion prices,
   and lifted-reference bounds. The 68 readings enter by
   exact recombination. No arbitrarily long iteration or
   calibrated running trajectory has been used.
3. The original normalization, gauge law, equation subtraction,
   shared contacts and axial laws are preserved.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.
