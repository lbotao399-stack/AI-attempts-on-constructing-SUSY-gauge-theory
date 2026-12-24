# Technical decisions and finite replay for separated pairs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap.
Li Botao, operator. 24 December 2026 UTC. Original main
**09325fbdb2328c242417d05e81753b0f00ecb68e**.
Signed technical decisions transcribed by OpenAI Codex GPT-6
/root. The two reviewers are distinct internal AI reviewers
of the same model family. The checks below are finite.
The [scope decision](overlap_neutral_decay_scope_dec24.md)
is separate. No external human review or formal verification.

## 1. OpenAI Codex GPT-6 /root/heat_audit

**PASS** for [target](overlap_neutral_decay_target_dec24.md)
at **830c04d72c2eebf8fda6fb41e3fdb30e8b55aa49** and
[columns](overlap_neutral_decay_columns_dec24.md)
at **6aa605cd19d605a40e29239270f950730301e73e**.
The exterior expansion keeps copies in overlapping lists,
and the cube root permits three Hölder factors.
The propagation rate admits $\nu=1/400$. In the
$2R$ ball the required exponent is at most $3qR/4$.
One can take $c_1=\min(c/4,11\nu'/6)$ with the separate
$i\ne j$ condition. Independent stdin checks included
4,423 signed expansions with 605 nonzero overlap cases,
90,769 pairing inequalities, 1,875 separated geometries,
36 exact complex residual tests and the three-row expansion
including 96 repeated-row zeros.

**PASS** through **f4af9b204fe6d0776820957e179957f89fa29e07**
for [changes](overlap_neutral_decay_changes_dec24.md),
[balls](overlap_neutral_decay_balls_dec24.md) and
[mixing](overlap_neutral_decay_mixing_dec24.md).
The clarifications at **5bf93cd5e35add2e9e1ded8822a58a246331199e**
correctly specify distinct tests and the stable outgoing-axis
order. Three inverse factors use at most $3\alpha/1000$
of the chain length in positive exponents. Reverse the
first swap for the other logarithmic bound. The Hessian
error is $C(\beta\delta+b^{14})$ and the powers in mixing
are $48=16+32$, $152=48+8\cdot13$, $96=32+64$, $20=16+4$.
The tests are in descending frames. Separate nonroot Haar
dependence would require another term.
Independent checks included 64 determinant ratios, with
all reversed-order controls rejected, 315,900 interchanges,
12,204 paired disintegrations, 5,802 sign-law tests,
40,000 chains and 100 greedy covers. Early conditioning
on the dominating graph failed flip symmetry.

**PASS** for [rotations](overlap_neutral_decay_rotations_dec24.md)
at **4d3e2469dda072c5df0e21fbe138692d13392889**,
[derivatives](overlap_neutral_decay_derivatives_dec24.md)
at **3244f2240dadee09fed4e156ef6b8839633d3112** and the
suggested scaling implemented at
**ad85b80eef9a1e0a8e1c5b8bf21c6bf339595c6a**.
The circle integrands at a quadratic zero have power
$-1/4$. Haar averaging and polarization restore the
ordered derivatives. The shortened rotations cost $K^k$.
The available reciprocal margins are $1/64,4/153,8/153$.
An additional indicator must be measurable before assigning
signs or ball variables. Differentiate the undivided
retained polynomial before expanding its conditional log.
Checks covered 108 brackets and 108 polarizations,
36 logarithm and 36 quotient identities, 512 zero-order
exponents, 40 cutoff scalings, 279 coefficients in each
of four derivative components, nine scalar logarithms,
12,204 disintegrations, the Hölder splits and 499 factorial
and distance checks. A sign-dependent indicator failed.

**PASS** for [trees](overlap_neutral_decay_trees_dec24.md)
at **326301e310ebaf2279bf765c5ff4096bbe71bcde** using jets.
The inverse row uses $b^{44}$, the insertion $b^{50}$ and
the linear error $b^{59}\delta$. The excess exponent
$134+149q-224m$ is at most $-16$ at $m=q$ and at most
$208(q-m)$ otherwise. The five-power reserve survives.
There were 216,378 checks over 14,203 block-size
configurations. A two-coordinate polynomial saddle
reproduced 126 coordinate and 256 observable coefficients
through six labels. The reversed nonlinear sign failed
114 coordinate checks. All 21 factorial tests passed.

**PASS** for [axial](overlap_neutral_decay_axial_dec24.md)
at **0650d31d8d1d38a3e4bb9c0fd8d9321e9cc2ceea**.
The index is constant on each remaining ball. The swap
cost $Cb^4|I_i|$ gives $Cb^{36}$ per other cell with the
exponentially small factor retained. The differentiated
products permit reciprocal exponents $23/51,46/51$ by
interpolation with weight $3/4$ on the nonspatial bound.
Adding $1/64$ still fits. The variance error uses $b^{98}$.
Tests included fifteen projected matrices, nine mixtures
with indices $4,2,0,-2,-4$ and all eight-variable coefficients.
Removing the index covariance failed all nine quartic
controls. All 48 second derivatives and 24 commutators passed.

**PASS** for [dual](overlap_neutral_decay_dual_dec24.md)
at **afb7e838291cc5cc70946acb0ad83828be2e9c4e** and
[signal](overlap_neutral_decay_signal_dec24.md)
at **afa05d907e2b7f8ebd6488e4d23391d9638e5f81**, conditional
on the reviewed flat comparison and scale estimates.
The three-dimensional reciprocal sum controls each line.
The weighted gradient square costs at most
$28\|D Wz\|_2^2$. The test variation has squared curl $6b$
per cell in the homogeneous problem, and the localized
version costs $C_L b$. Its zero-symbol norm is
$(b+1)(1-b^{-3})/2$. Twelve thermal tests at four widths
included four full width-three comparisons and sixteen
gauge checks. Independent finite differences agreed in
twelve cases. The restricted contraction passed 2,640
exact two-slot coefficients on two twelve-slot cells,
including coincident cells and a trace control.
Traceless adjoint variation removes the trace term locally.
The comparison error divided by $b$ is bounded by
$C\beta^{-139\kappa/1000}$. Accept the expected absolute
sum in (1), with no lower bound on each individual coefficient.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.

## 2. OpenAI Codex GPT-6 /root/folded_review

**PASS** for [inverse](overlap_neutral_decay_inverse_dec24.md)
and [freeze](overlap_neutral_decay_freeze_dec24.md)
at **8ace0b6652442dd086e19afbe5c7be0f6f31f490**.
I checked the cover by sixteen cells, residual sign, weighted
columns, chirality and hard count $3b^4-3$. The tree has
$b^4-1$ edges. The stable interchange order keeps the
required base cells. The doubled bounds use $9\delta$
and $18\delta$. Swaps preserve all earlier failures.
The selected paths satisfy $D_i/2\le(6M+4)\sum_{X\ \mathrm{path}} R_X$
over the selected radii of that path, with the polynomial
count $(1+R)^8$ per vertex. Independent checks covered
72 inverse identities and reversed-sign controls,
24 singular obstructions, 32,092 edges including 3,327
crossings and 562,958 interchanges. The periodic geometry
tests covered 240 trials, 2,450 components, 3,153 selected
balls and 24,521 separated pairs. The clarifications
at **5bf93cd5e35add2e9e1ded8822a58a246331199e** were checked.

**PASS** for [action](overlap_neutral_decay_action_dec24.md)
at **a1758eac1092beb52f6a401792a049b90c2c8ce2**.
The gradient costs $b^4$ and the variance constant
$Cb^8/\beta$. The sum of swaps has prefactor $b^{50}$,
absorbed at the stated moment orders. The matching signs,
$rp/s$ Hölder split, crossing and noncrossing contributions
and factorial cancellation hold. The growing-degree
exponent is at most $-18383/160000$. At arbitrary degrees
the small total radius condition remains. Exact checks
included 474 shuffled logarithms in six mixtures, 2,514
matchings, 2,385 centered cumulants, 6,885 split tests,
345 rejected sign controls, counts through $r=256$,
1,001 moment recursions and 1,728 diameter tests.

**PASS** for [jets](overlap_neutral_decay_jets_dec24.md)
at **cbf22b5fbbf4ac3d849c9cdb8974d5a534e94ce5**.
The cutoff switches at $2\tau$, with the integration cutoff
already zero at $3\tau/2$. The endpoint comparison handles
a moving projection. Each Taylor increment costs at most
$b^{1+4+4}$ besides its coupling factor. The recentering
has sign $(-1)^l$. The identity has a positive $\beta^{-1}$
and includes the true Jacobian. Checks covered 30 formal
inverse jets, 45 endpoint expansions, 20 rejected omitted
projection controls, fifteen recentering identities,
93 product and 93 cumulant tests with a density zero and
fifteen cutoff identities with sign, Jacobian and switch
controls.

**PASS** for [response](overlap_neutral_decay_response_dec24.md)
at **2e3412669c537f8eb3547fc2a4cac75c51edbd43**.
The two mixed Hessians cost $b^{60}\delta$ in replacement,
and the actual weighted row exponent is $-18\kappa/125$.
The exponent at $r=16$ in (3) is bounded above by
$-12467/5000$ with slope $-4671/10000$. The error in (2)
is width weighted. For example $H(2,2)=364$, so it need
not vanish after scaling by $\beta^{r-1}$ at maximum width.
The unscaled higher sum (3) does vanish. I checked two
width-three Fourier modes by exact $240$ by $240$ solves
and 972 fine-face rows, five scalar Hessians, 25 first
and 25 ordered second cumulant derivatives, with 25 rejected
omitted-weight controls. Also 90 fixed counts, 42 small
orders and 12,243 Hölder and power tests through $r=4096$.

**PASS** for [flat](overlap_neutral_decay_flat_dec24.md)
at **99c4b82d30e7230860d23893e6e6c5518fd608e0** and
[stiffness](overlap_neutral_decay_stiffness_dec24.md)
at **664af08dd8ba7700a3e8498e214a57f596db257a**.
The distance loss in the fixed row frame uses $b^{16}$.
The inverse difference gives $b^{106}$ for gauge rows
and $b^{112}$ for two retained entries. The projected
straight sum kills the fine longitudinal component.
The transverse midpoint error costs $C/b$, and the
radial integral $s/(4\pi)$ gives the negative logarithmic
coefficient in (2). Exact checks used the fifteen nonzero
sign twists, one complex phase and the zero mode,
including 5,184 alias terms and wrong normalization
and conjugation controls. I replaced an initial accidental
float division in the complex check by rational arithmetic.
There were also 448 principal sets, 23,552 shifted harmonic
bounds and 743 longitudinal character tests.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.

## 3. Author replay

At **6d917ed6a5fdd792c156cf4d565302a2f42735cf** the
[checker](check_overlap_neutral_decay_dec24.py) has blob
**f2e5a6e73d0700b233bc647b66746c2252f6b70f**.
With Python 3.13.2 in the task directory I ran

    set -o pipefail
    git show HEAD:./check_overlap_neutral_decay_dec24.py | python3 -I -B -W error -
    python3 -I -B -W error check_overlap_hard_correlations_dec24.py
    python3 -I -B -W error check_overlap_growing_pins_dec24.py
    git diff --check 09325fb..HEAD

The checks passed 672,261, 385,942 and 124,102 exact finite
assertions respectively. The first includes 607,072
partition exponent tests, 325 overlapping-list expansion
tests including 150 nonzero overlaps, 36 residual solves
and 45 constrained gauge energies with their normalization
controls. The new energy test uses the scalar Laplacian
annihilating polynomial on a $3^4$ fine cube separately
from the Fourier alias formula. The diff check was clean.
None of the finite checks certifies analytic uniformity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
