# Independent review of the complete current-normalized error bound

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. This is a distinct internal AI analytic review
and an independent exact replay, not a human referee report or formal
proof-assistant certification.

## Decision and frozen objects

**Pass, with the precise scope stated below.** The proof establishes
the claimed uniform error bound for both original current-normalized
quadratic quantities at the actual prescribed coupling, including all
admissible negative masses and all retained kernel strata. It does not
compute the signed centers or meet an unfinished mass-tuning leaf.

| Reviewed object | SHA256 |
|---|---|
| `source_error/full_berezin_current_normalized_error.md` | `d6e8397fe753b99b107b96d5801380956854975edf5d4459b84dac4cf2cde0d5` |
| `source_error/verify_full_berezin_current_error.py` | `58485c6f8348d5c2cc072f0c1f4c2fddb22fdd0461dd2d438cdad20fa696d8a0` |
| `source_error/full_berezin_current_error_certificate.json` | `22565683d8364b250dc46db3f8dac47aeefc17b7d93ec73450955766084fe984` |
| Independent stdout, `comparison/source_error_independent_replay.json` | `22565683d8364b250dc46db3f8dac47aeefc17b7d93ec73450955766084fe984` |

The reviewer ran
`python3 -I -B source_error/verify_full_berezin_current_error.py`
independently. All five scientific method groups passed; the complete
stdout is byte-identical to the frozen certificate. No physical gauge
integral was evaluated by that replay.

## 1. Fine approximation and complete source transfer

The proof uses precisely the exact original slice-one block. Every
original source has zero fine Majorana part. The original clover probe
still depends on fine gauge links, so its coefficients remain inside
the same fine Haar integral. Both the exact and finite expressions
retain the original gauge weight, four source outputs, both readouts,
bare mass and antiperiodic seam. Their quadratic products use two
independent histories.

I checked the mass-cap constants directly:

\[
\frac{3}{4-1/2592}=\frac{7776}{10367}<\frac45,
\qquad
\frac1{1-1/2592}=\frac{2592}{2591}<2,
\]
\[
\frac{6\cdot10367}{2591}<25,
\qquad
8+\frac1{2592}+\frac{2592}{2591}<10.
\]

The Neumann tail is bounded by
`(2592/2591)(7776/10367)^L`; the logarithmic Pfaffian tail is bounded
by `25 N^3 (7776/10367)^L`. The Pfaffian expression uses the branch
fixed by scaling the original fine hopping from zero. Its tail, not
an unspecified logarithm or a dropped phase, is the object bounded.
The full fine Pfaffian norm is at most `8^(6 N^3)`.

The charge-conjugation relation makes every finite inverse insertion
and every interpolated retained matrix skew. This permits the same
source-polynomial estimate along the complete line segment, without
assuming a retained inverse.

## 2. The two-source Pfaffian estimate at singular matrices

The retained dimension is `12(N-1)N^3`. A unitary change of all
coordinates can place the two original rows in their two-dimensional
row span. This is an exact change of every integration coordinate,
with unit-modulus measure factor. It does not remove a physical
coordinate or alter a source. The ordered two-source coefficient is
the product of the row exterior coefficient and the complementary
Pfaffian. Its matrix degree is exactly

\[
6(N-1)N^3-1.
\]

The row exterior coefficient has modulus at most the product of the
two row norms. The complementary matrix norm is no larger than the
full matrix norm. Squaring its Pfaffian gives its determinant, which
proves the stated source bound with that exact exponent.

At any fixed skew matrix, the unitary skew-congruence normal form
turns its Pfaffian derivative into a sum with one term per remaining
pair. Each term contains one perturbation entry and all the other
singular-value factors. The exact derivative coefficient is therefore
`6(N-1)N^3-1`, and the norm power decreases by one. The unitary
transformation may be held fixed when taking this directional
derivative; no derivative of a moving frame is omitted. The
polynomial identity covers zero singular values and then integrates
along the straight segment. The argument does not divide by either
the vacuum Pfaffian or a two-source coefficient.

The exact replay independently checked direct Berezin coefficients,
bordered Pfaffians and polynomial directional derivatives in three
eight-variable cases: an invertible matrix, one zero skew pair, and
two zero skew pairs. In the last case the original two-source values
vanish while some of their matrix-direction derivatives do not. These
are appropriate algebra checks of the claimed singular scope. They
are not physical Wilson gauge configurations.

## 3. Original row norms and the complete readout error

Each original fundamental clover has norm at most one. Its three
anti-Hermitian generator coefficients have Euclidean norm at most two.
The six curvature planes and complete Clifford factors then give
local operator norms at most twelve for `chi` and `S_0`, and six for
`T_0`. Spatial sums have disjoint input sites. The two times in each
centered difference also have disjoint fermion supports. These facts
justify the declared bounds on complete source matrices; no spinor
readout is selected or omitted.

Each charge/spin trace has trace norm four. Hence

\[
4\cdot12\cdot12=576.
\]

Normalized product Haar measure has mass one, the original gauge
weight lies in `[0,1]`, and the charge Pfaffian has modulus one.
The absolute bound on all six raw amplitudes follows with the
conservative factor

\[
576N^2 10^{6N^4}.
\]

For the difference, the exact Pfaffian change and the complete
retained source-polynomial change both enter. I checked the rounded
coefficient explicitly:

\[
75N^3+\frac{18}{5}N^4
\le \left(\frac{75}{36}+\frac{18}{5}\right)N^4
=\frac{341}{60}N^4<6N^4.
\]

Thus the error on each one of the six integrated readouts is bounded
by its stated common amplitude bound times
`6 N^4 (7776/10367)^L`. This is a bound after every retained Berezin
and original Haar integration. It is not merely an inverse estimate
on the fine matrix, and its use does not require a positive retained
Pfaffian density.

## 4. Quotient conditioning and the explicit original trajectory

For this review paragraph use the same three temporary scalars as
the reviewed proof: `M` bounds each exact amplitude, `h` is a positive
lower bound for the exact `hat c_2`, and `e` bounds each value error.
When `e<=h/2` and `e<=M`, the exact two-product numerator error is
at most `4 M e+2 e^2<=6 M e`. The approximate numerator modulus is
at most `8 M^2`. Since the original `hat c_2` is positive,

\[
\left|\widehat c_2^2-(\widehat c_2^{[L]})^2\right|
\le\frac52\widehat c_2 e,
\qquad
|\widehat c_2^{[L]}|\ge\frac12\widehat c_2.
\]

These imply the common error bound

\[
\frac{6Me}{h^2}+\frac{80M^2e}{h^3}
\le86\left(\frac Mh\right)^3\frac eM
\le128\left(\frac Mh\right)^3\frac eM.
\]

It applies to both original numerators with the same denominator.
It also applies if a finite center is complex. It does not require
the physical response determinant to be nonzero.

The inherited complete-current theorem supplies exactly

\[
\widehat c_2\ge
N^{-3}e^{-2200N^4}\beta_N^{-64N^4},
\qquad\beta_N=4\log N.
\]

This is an input theorem, not new credit. Substituting its lower bound
and the complete readout upper bound gives the coefficient

\[
128\cdot6\cdot576^3=146767085568<36^8.
\]

The stated depth

\[
L_N=\left\lceil5\left[
N^4(6700+192\log\beta_N)+(p+20)\log N\right]\right\rceil
\]

cancels the full `192 N^4 log beta_N` term and leaves
`exp[-N^4(100-18 log 10)] N^(-p-1)` times that explicit coefficient.
The inequalities `log 10<3` and `7 log N<=7N<=46 N^4` finish both
current-normalized errors at `N^-p` for every required `N`.

The hypotheses are not assumed circularly. The numerical expression
on the right side of the bound is established first. It implies

\[
25N^3\left(\frac{7776}{10367}\right)^{L_N}
\le\frac{25}{768N}<1,
\qquad
\frac eh\le\frac1{128(M/h)^2}<\frac12.
\]

Thus it supplies the logarithmic-tail and positive-current-denominator
hypotheses before applying the analytic estimate. At `N=36,p=2`, the
independent rational-logarithm replay certifies exactly

\[
L_{36}=60560460022,
\qquad N^{-p}=\frac1{1296}.
\]

Only this integer and its enclosing logarithm arithmetic were
computed. The hopping sum at that depth and the physical gauge
integrals were not executed.

## 5. Contacts, corrected scope and acceptance boundary

The finite mass and gauge derivatives are the derivatives of the
complete ordered finite series. Their product boundary terms cannot
be replaced by an unqualified inverse-square identity. The exact
replay checks this distinction at depths one, two, three and five.
The mass shortcut happens to be exact at depth one; the final checker
records that exception. The original `Sigma` formula is correctly
restricted to the exact law. It is not used to identify a finite-depth
score with an unmodified insertion in a changed Gaussian.

The local ghost at `t>=12` acts trivially on all fine data and on the
blocked probe. Thus the raw finite-depth Ward identity is valid at
every depth. During review I requested that this unconditional
statement be written with hatted amplitudes: a normalized version
would also require a nonzero finite-depth partition function. The
frozen proof now states exactly that distinction. No such partition
hypothesis is needed for the two current-normalized ratios.

The Ward identity holds even at an insufficient approximation depth.
It therefore cannot substitute for the quantitative source-error
certificate. Conversely the error certificate leaves both signed
centers unevaluated. It supplies no lower bound for the absolute
physical response determinant and no mass with the required
`N |P/hat delta|` limit. A derivative accuracy theorem is also not
inferred from value accuracy alone.

The verified result is a uniform approximation-error supplier at the
actual prescribed trajectory. Under the unchanged B08.3 rubric it
does not discharge B08.3.3, B08.3.4 or B08.3.5. This review awards
zero completion credit.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
