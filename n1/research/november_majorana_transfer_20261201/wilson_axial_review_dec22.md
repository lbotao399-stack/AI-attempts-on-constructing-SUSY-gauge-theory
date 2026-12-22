# Internal AI review of the Wilson axial insertion and selection

Issue #270. Human operator Li Botao. Reviewed against input main
`e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f` and the two requested
proof commits below. This review assumes measured patch (1) in
`wilson_measured_patch_dec22.md` exactly as stated; that proof is outside
this review's scope.

## Reviewed files and hashes

| File | Commit | SHA-256 |
|---|---|---|
| `wilson_axial_symbol_dec22.md` | `e065d63bce2764d317ebf44f6d52adf2d6c7292a` | `0b8c84656ea42cda63623429f99b9fbf22c80ec48c27b191122fad8a32237202` |
| `check_wilson_axial_symbol_dec22.py` | `e065d63bce2764d317ebf44f6d52adf2d6c7292a` | `636aaf29e6b44c5aa6778277e56089fcdd2b21cc196ea97b501f6848ac2c5598` |
| `wilson_axial_selection_dec22.md` | `2316507792339fd9d42ed91c07ab602dda665027` | `15a00a3ec733c3775dcad149e0e3a58f303b51a7483ff2fb1bd6e2e52c6b02b2` |
| `check_wilson_axial_selection_dec22.py` | `2316507792339fd9d42ed91c07ab602dda665027` | `4d0c846b56c7c4782fd6bf9d0f7621415fea9521546f050c083d4afd9cf72471` |
| Assumed measured-patch input | `e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f` | `11b7b6f1c3cc561fe03bfb95338889a1131ea82ae4038f3189b50e6009f762fa` |

## Findings

No material analytic or technical defect was found in the stated scope.
The result remains a supplier for the measured local axial breaking
contact; it does not prove the B08.4 quotient estimate or a complete
mass trajectory.

The normalization in the axial-symbol computation agrees with the
original Wilson convention. With the original link parameterization,
transverse covariance and adjoint generators, the free contraction uses
$$
\sum_{\mu\ \mathrm{axes}}\cos^2(q_\mu/2)\Pi_{\mu\mu}
=4-F/\widehat q^2.
$$
Consequently the contribution on one color column is
$$
3G_0+\int\frac{4-F/\widehat q^2}{F}\frac{d^4q}{(2\pi)^4}
=3G_0+4I_W-G_0=2G_0+4I_W=\alpha_*.
$$
The trace over the three adjoint columns gives the stated
`3 r^4 α_*` term. This is the positive opposite of the additive
one-loop critical-mass coefficient in the cited convention. The
checker also tests the rational momentum identity and filter telescoping
on its finite sample.

For fixed integer `r`, the filtered row is a finite polynomial. The
proof's tree-frame reduction, exact identity
`q_0-1=-|q-1|^2/2`, and vanishing traced linear coefficient provide the
two link differences needed to divide by `g^2`. In
`tr_spin(Y_r^\dagger Y_r)`, the `\mathcal R_r^\dagger\mathcal R_r`
term has four such factors before division by `g^4`, the terms linear
in `\mathcal R_r` have two before division by `g^2`, and the remaining
term is constant. These are fixed-patch expansions, so the measured-
patch assumption applies with bounded degree and diameter at each fixed
`r`; the argument does not claim a patch estimate uniform in growing
`r`.

The filter kernel estimate has the four-dimensional heat bounds
`C(1+j)^-2` for its mass and `C(1+j)^-5/2` for its first difference;
its spatial tail follows by integration by parts.
The stationary first-variation covariance has spectral bound
`C/\widehat q^2`; the squared-correlation sum through distance `C_0 r`
is bounded by `C(1+log r)`. Wick pairing therefore bounds the variance
by `C r^4(1+log r)`. The second-variation estimate uses the
differentiated recursion before summation; its pointwise bound
`C r^{3/2}` yields the reported errors `C r^{7/2}` for the
Wilson contact and `C r^{11/2}` for the mass matrix after the tent
weights. No missing constant color factor or local-parameter
subtraction was found.

The local Wilson parameter correction in the contact identity is
necessary and is retained. Summing the covariant difference squares
alone would omit the `R_f S` term; moving that symmetric free difference
to the tent parameter gives the stated bound `C r^2` for the absolute
second-difference sum. This supports the local-parameter error estimate.

The two equation rows use the original Wilson equation and subtract
their mutual equation-equation contact before reading the axial
bilinear. The cited source identity is undivided and extends across
Pfaffian kernels. Its ordered two-row sign gives
$$
-2\mathrm{i}\,C\gamma_5\,\psi^\dagger
\left(m\alpha+\tfrac12\{R,\alpha\}\right)\psi,
$$
with both equation-to-bilinear pairings retained. The transpose relation
for `D_0^\dagger D_0` converts the two transported rows to
`C\gamma_5\psi^\dagger`; the fixed Euclidean charge convention is
consistent. The subtraction removes the specified mutual equation
contact only. The finite exterior-algebra checker tests the sign,
singular complements, and nonzero saturated contacts.

The passage from the Gaussian coefficient to the compact signed
history is conditional on the assumed measured patch theorem. For each
fixed `r`, its normalized scalar limit is the same Gaussian polynomial
evaluation, including for the signed insertion
`tr_spin(Y_r^\dagger Y_r)`; no positivity of the full inserted history
is used. The common finite selection test is a valid diagonalization
over `r` after fixed-`r` convergence: it compares squares without
dividing by small sheet norms, includes a strict lower bound on those
norms, and leaves sufficient slack for all sufficiently large fixed
candidate windows. The thermal denominator is the positive transfer
partition, while the signed observables themselves need not be
positive.

Continuity in `m`, the strict endpoint signs, and positivity of
`B_N(\mathcal M_r)` give a zero of the measured contact. Avoiding the
finite zero set of the nonzero determinant polynomial permits rational
regular masses with the prescribed `N^{-2}` contact tolerance. The
resulting mass estimate and the uniform test over
`r_N/2 \le l \le r_N` follow from the displayed estimates. The separate
moving-endpoint option explicitly gives up the contact-rate conclusion,
as required by its different tolerance.

The scope statement in §4 is correct: the contact is not the
supersymmetry numerator `P_t`, and regularity of `\widehat\delta_t` does
not control `P_t/\widehat\delta_t`. The proof does not establish
`N|P_t/\widehat\delta_t|\to0`, complete B08.4, or equality of the two
mass prescriptions in physical units. This is a bounded local
normalization supplier, not a full Ward-mass result.

## Commands and results

```text
python -I -B n1/research/november_majorana_transfer_20261201/check_wilson_axial_symbol_dec22.py
PASS 123245 rational or modular scalar checks

python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_axial_selection_dec22.py
PASS 5037 exact assertions, including 104 nonzero singular contacts
```

The first attempted invocation with `python3 -I -B` stopped at import
because that interpreter has no NumPy; rerunning the same script with
the available `python` interpreter passed. These scripts check the
finite identities described in their source. They do not prove the
uniform Gaussian estimates, measured-patch limit, integral
certification, or any large-volume quotient.

Signed by OpenAI Codex GPT-6 Luna `/root/axial_review_dec22`.
Internal AI review; not external human refereeing or formal verification.
