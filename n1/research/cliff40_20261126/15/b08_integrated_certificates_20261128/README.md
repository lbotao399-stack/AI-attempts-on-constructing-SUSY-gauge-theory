# Complete negative-mass bounds and integrated-sign certificates

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
28 November 2026, America/Los_Angeles. Issue 149, task `cliff40-15`;
continuation of PR 166, original Wilson–Majorana route.

**Outcome:** three new bounded results have distinct internal analytic
reviews. They do not yet construct the required physical tuning.
The accepted score remains

\[
\boxed{\frac{2021}{50}+0=40.42<40.50.}
\]

The complete original fields, source coefficients, current outputs,
cubic insertion, thermal signs and signed physical normalization remain.
The map, criteria, ledger and both assessment files are unchanged.

## 1. Full negative-endpoint Wilson gap and Ward bounds

For every original admitted period, with the original thermal seam,

\[
m=-\frac1{2592},\qquad
\max_p\|I-U_p\|\le\frac1{311040}
\quad\Longrightarrow\quad
\boxed{\sigma_{\min}(D_W(m))\ge\frac1{4320}}.
\]

The full-shift calculation gives

\[
D_W(-1)^\dagger D_W(-1)
\ge\left(1-48\max_p\|I-U_p\|\right)I,
\qquad
\frac1{2592}-\frac{48}{311040}=\frac1{4320}.
\]

For circular time separation `t`, with `1<=t<=N/2`, and every
nonnegative integer mass-derivative order `r`, the complete inverse obeys

\[
\left\|\left.\partial_m^rD_W(m)^{-1}(t,0)
\right|_{m=-1/2592}\right\|
\le r!e(t+4320)^{r+1}
\left(\frac{4321}{4320}\right)^{-t}.
\]

The original conditional cubic Ward readout `b_i` retains all twelve
direction/color terms and all three Wick pairings. Its full bound is

\[
\left|\left.\partial_m^r b_i(m;U)\right|_{m=-1/2592}\right|
\le(r+1)!\left(18432+29859840g^2\right)N^3
e(t-1+4320)^{r+1}
\left(\frac{4321}{4320}\right)^{1-t}.
\]

These are conditional estimates on the stated smooth region; no
integrated Ward identity is imposed at a fixed gauge field.
[Complete proof](ward_mass/negative_mass_complete_gap.md) ·
[distinct review](acceptance/negative_gap_analytic_review.md).

## 2. Every raw source coefficient and the full winding response

In this paragraph `t` is the inherited raw-source weight, not time.
The complete source norm `||P_m||_t` sums every original source subset.
At the same negative mass and plaquette bound,

\[
\frac{\|P_m(U)\|_t}{|w_m(U)|}
\le(1+4320^2t^2)^{3N^4},
\qquad
0\le t\le\frac1{4320N^2}
\Longrightarrow\|P_m(U)\|_t\le e^3|w_m(U)|.
\]

For any two choices of seam signs, denoted by `sigma` and `sigma'`
only for comparison, the full norm satisfies for every `t>=0`

\[
\left|\log\frac{\|P_{m,\sigma}\|_t}
{\|P_{m,\sigma'}\|_t}\right|
\le207366N^3\left(\frac{34559}{34561}\right)^N.
\]

Every proposed double hop in a single oriented direction cancels by
the full Clifford identity `(I+gamma_mu)(I-gamma_mu)=0`. Consequently
the logarithmic trace can first wind at polynomial degree `N`.
The mass and original single-link responses first wind at degree `N-1`;
their respective exact bounds are

\[
1791642240N^4\left(\frac{34559}{34561}\right)^{N-1},
\qquad
1194428160\left(\frac{34559}{34561}\right)^{N-1}.
\]

All sixteen comparison spin structures retain the whole original
matrix. The physical spin prescription is unchanged. The comparisons
control magnitudes and responses, not Pfaffian phases. Integrating
them retains the ratio of the absolute restricted Pfaffian integral
to the original signed partition.
[Complete proof](negative_source/complete_source_spin_comparison.md) ·
[source and link review](acceptance/negative_source_analytic_review.md) ·
[separate whole-proof review including mass response](negative_source/ward_mass_analytic_review.md).

## 3. A complete finite-regulator criterion for the actual integrated sign

Keep the exact original polynomial numerator on two independent gauge
histories. The full weighted Haar generator annihilates integrals of
its smooth total derivatives. At each fixed finite regulator, the
original integral is strictly positive if and only if a rational
polynomial total-derivative correction makes the complete kernel
strictly positive on every original gauge configuration. The proof
uses a weighted elliptic equation on the full compact link group,
followed by polynomial approximation with derivatives.

The original residual criterion instead requires **four independent
histories**, because it compares the square of the integrated
determinant with the square of the integrated numerator. It is not
the integral of the pointwise square of a two-history kernel.
The complete original total gauge-coordinate degrees are bounded by
`24N^4+12` for two histories and `48N^4+24` for four histories.

A complete full-link auxiliary example has a kernel with both signs
but a corrected kernel identically equal to one. This demonstrates
how exact integration cancellations can be retained. That auxiliary
kernel is not the physical Ward numerator. The paper supplies no
actual physical certificate and no uniform bound on certificate degree.
[Complete theorem and calculation](integrated_tuning/weighted_haar_sign_certificates.md) ·
[distinct review](integrated_tuning/coordinator_analytic_review.md).

## 4. Executed verification and provenance

| Primary scientific program | Declared exact groups | Internal assertions |
|---|---:|---:|
| Negative gap and complete cubic insertion | 7 | 220 |
| Complete source and sharp winding response | 6 | 247 |
| Full-history weighted Haar certificates | 6 | 4574 |
| Total | 19 | 5041 |

The complete period-three Wilson fixture retains all `972` coordinates.
It checks the first nonzero winding trace differences at degrees
`3`, `2`, and `2`. Its noncommuting rational links test algebra;
they are not claimed to satisfy the smooth-field premise. The analytic
gap supplies convergence on that premise. Auxiliary matrices and
engineered kernels are explicitly distinguished from original fields.

Commands from this directory:

```sh
python3 -I -B ward_mass/verify_negative_mass_complete_gap.py
python3 -B negative_source/verify_complete_source_spin_comparison.py
python3 -I -B integrated_tuning/verify_weighted_haar_sign_certificates.py
```

The source checker needs SymPy and python-flint. In the execution
runtime python-flint is in the user site; the failed isolated-mode
attempts and successful ordinary execution are recorded separately.
The other two programs require SymPy. Distinct reviewer replays do
not add new primary groups.

Both repository validators and all `18+7=25` consistency tests passed
on the recorded exact source mirror. They verify accounting and
provenance, not the analytic arguments. This was a partial mirror,
not a claim of a complete local checkout; the 42 relevant exact blob
matches are recorded. Hosted validation belongs to the actual
published commit and must be observed separately.

The authors, substantive contributions, separate internal AI reviews,
source pins, commands and exact file hashes are collected in
[verification_manifest.json](verification_manifest.json).
These reviews are not external human refereeing or formal verification.

## 5. Original acceptance still required

The original common-coupling construction remains

\[
g_N^2=\frac{K_0}{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\]

One fixed positive `K_0` may be chosen, including a sufficiently small
one, but it must be shared by the entire construction. Exact roots,
uniqueness, a nonzero slope, or a new stronger rate are not imposed.
The smooth-region estimates do not yet control the original signed
rough contribution relative to the actual retained current signal.
The finite-regulator certificate equivalence does not construct the
needed positive mean or a certificate for that original kernel.

No full `N=36` physical integral was evaluated, and no actual tuned
mass was produced. B08.3.3–B08.3.5 remain incomplete. Under the
unchanged map, one full endpoint sign would give `40.47`, both
compatible signs would give `40.52`, and a complete original residual
construction would give `40.60`. No fractional credit is introduced
to reach the requested number.

[Independent acceptance audit](acceptance/packet_scope_review.md) ·
[original coupling and quantified scope](acceptance/unchanged_scope_and_running_constant.md).
