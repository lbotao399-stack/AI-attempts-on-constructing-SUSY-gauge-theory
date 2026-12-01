# Fixed-coupling determinant coexistence investigation

29 November 2026. Human operator: Li Botao.
Researcher: ChatGPT, GPT-6 Astra Pro, `/root/fixed_regularity_31`.
Input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
Original Wilson–Majorana B08.3, independent mass-tuning lane.

**No new actual regular small-residual mass or endpoint sign is proved.**
The identities below make explicit the physical mass-source data that a
fixed-coupling exclusion would need. They follow from the inherited complete
source response and common-zero theorem; they are not additional completion
suppliers or new scientific check groups.

## 1. Exact fixed coupling and inherited strict-witness formulation

Keep the original complete signed physical law and

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad \beta_N=4\log N,\quad g_N^2=1/\log N.
\]

The original independent products are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1,
\qquad
\mathfrak m=P/\widehat\delta.
\]

Every hatted entry is integrated separately with its original oriented
Pfaffian and complete source insertion. The existing scalar certificate,
for any requested positive rational precision `eta`, already proves

\[
\widehat\delta\ne0\text{ and }N|\mathfrak m|<\eta
\quad\Longleftrightarrow\quad
P^2-(\eta/N)^2\widehat\delta^{\,2}<0.
\]

Its evaluation uses every original Haar variable, complementary Pfaffian
minor, and a certified rational enclosure of `4 log N`. Its search halts
if and only if a strict witness exists. Thus replacing it with a local
slope certificate, a mass grid, or generic common-factor removal does not
by itself establish a new fixed-coupling witness.

## 2. The leading complete mass-source direction at a common zero

The original positive Wronskian and complete current identities give

\[
\widehat c_1\partial_0^c\widehat c_1-
\widehat c_2\partial_0^c\widehat c_2>0,
\qquad
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\widehat\tau_1=\widehat\tau_2=0.
\]

At such a mass, let `k` be the smallest mass-derivative order for which
the pair of electric readouts has a nonzero derivative. The order is
finite: at least one electric readout is not identically zero, since the
original determinant is a nonzero polynomial.
The inherited scalar mass insertion is

\[
\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x.
\]

The superscript `Sigma^k` means insertion of its full kth power before
integration, with every coincidence retained. Since the canonical sources
have their full mass dependence included before passing to the original
polynomial representation,

\[
\partial_m^k\widehat\tau_i=(-1)^k\widehat\tau_i^{\Sigma^k}.
\]

Differentiating the complete independent products gives

\[
\begin{aligned}
\partial_m^kP
&=\sum_{j=0}^k\binom{k}{j}
\left[
\partial_m^{k-j}(\partial_0^c\widehat c_1)
\partial_m^j\widehat\tau_1
-\partial_m^{k-j}(\partial_0^c\widehat c_2)
\partial_m^j\widehat\tau_2
\right],\\
\partial_m^k\widehat\delta
&=\sum_{j=0}^k\binom{k}{j}
\left[
(\partial_m^{k-j}\widehat c_1)
\partial_m^j\widehat\tau_2
-(\partial_m^{k-j}\widehat c_2)
\partial_m^j\widehat\tau_1
\right].
\end{aligned}
\]

At the chosen common zero all terms with `j<k` vanish by the definition
of the order. Consequently the exact first nonzero pair is

\[
\begin{aligned}
\partial_m^kP
&=(-1)^k\left[
(\partial_0^c\widehat c_1)\widehat\tau_1^{\Sigma^k}
-(\partial_0^c\widehat c_2)\widehat\tau_2^{\Sigma^k}
\right],\\
\partial_m^k\widehat\delta
&=(-1)^k\left[
\widehat c_1\widehat\tau_2^{\Sigma^k}
-\widehat c_2\widehat\tau_1^{\Sigma^k}
\right].
\end{aligned}
\]

The displayed linear map has determinant equal to the positive Wronskian.
Thus its two outputs cannot both vanish. If the first output vanishes,
the second is nonzero and the numerator has higher vanishing order than
the determinant. Nearby original regular masses then have residual tending
to zero. If both outputs are nonzero, the limiting residual is exactly

\[
\frac{
(\partial_0^c\widehat c_1)\widehat\tau_1^{\Sigma^k}
-(\partial_0^c\widehat c_2)\widehat\tau_2^{\Sigma^k}
}{
\widehat c_1\widehat\tau_2^{\Sigma^k}
-\widehat c_2\widehat\tau_1^{\Sigma^k}
}.
\]

If the determinant output vanishes while the numerator output does not,
the original quotient has a pole. The common-zero mass itself is excluded
in every case. These alternatives are the inherited order classification
written in complete mass-source form. No orientation or vanishing bound
for the actual inserted electric pair was obtained at `beta_N`.

## 3. Actual variation bounds and why no candidate was certified

The inherited all-order current theorem supplies upper bounds for every
complete connected mass derivative at fixed coupling. The constructive
scalar certificate also gives explicit polynomial upper bounds for
`|partial_m P|` and `|partial_m widehat delta|`, once its complete coefficient
bound is computed. Those estimates can transport an already certified
nonzero determinant value across a sufficiently short mass interval.

They do not give a signed numerator slope or a nonzero determinant value
at a candidate mass selected for a small residual. In particular, the
positivity of the physical Wronskian does not orient the inserted electric
pair in Section 2. Positivity of the full electric/magnetic Gram likewise
does not exclude simultaneous vanishing of the two mixed readouts.

The positive leading mass coefficients guarantee regular masses in every
positive-length cap interval; their exact degrees are

\[
\deg_mP=12N^4-2N/3,
\qquad
\deg_m\widehat\delta=12N^4-2N/3-1.
\]

They give no small value of `P/widehat delta` on that interval. The
conditional PR 209 theorem also does not decide the reduced resultant
at the prescribed `beta_N`. A countability argument cannot choose away
that prescribed parameter.

No physical candidate readout, signed slope interval, determinant exclusion
at a candidate, or uniform residual tail was calculated in this
investigation. No full `N=36` integral was executed. A finite-prefix root
is not imposed as an additional acceptance condition: the missing tail
statement remains the original one on the prescribed running trajectory.

## Exact current-input sources

All repository paths below are at
`aad702ebd2ead6444967c0ba198f9ce6bb843c8b`, under
`n1/research/cliff40_20261126/15/`.

- `b08_actual_tuning_20261128/tuning/original_scalar_residual_certificate.md`,
  Git blob `9bd4840d41425387960150445cc9ffd27f09ee9f`: fixed-coupling strict
  certificate, rational Haar evaluation and conditional termination.
- `b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md`,
  Git blob `878b4443251dbf02417eccb338b9781de718b051`: invertible current
  relation, common-zero multiplicities and allowed nearby regular witnesses.
- `b08_critical_control/response/all_order_full_current_mass_jets.md`,
  Git blob `6e86f5e8e26474f11afa0abf7e01cda51a86f7ff`: complete connected
  mass derivatives and their explicitly nonrelative scope.
- `b08_numerator_conditioning/conditioning/constructive_original_mass_calibration.md`,
  Git blob `9d3f56eb7848cbe298b6d329844c4597c3f19e83`: regular masses on
  every prescribed interval, without residual localization.
- `b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md`:
  original mass insertion, full Pfaffian score and kernel continuation.

Accepted increment from this investigation: **0**. Reviewed score: **40.44**.
No ledger, criterion, PR 210 file, or remote branch is modified.
