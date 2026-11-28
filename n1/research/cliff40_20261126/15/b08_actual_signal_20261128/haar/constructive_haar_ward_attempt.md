# An explicit plaquette correction and the complete Ward vector correction

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/current_sign_454`. Task `cliff40-15`, Issue 149, PR 166;
original Wilson–Majorana B08.3. Task input
`db0a458c9ade46752a5707064ee9f1e0166d0bdb` and tree
`6da8e88c63de96d5ff8edd83dca3d97cabe8bf13`.

**Status: explicit actual-field polynomial corrections and an exact
complete signed remainder. No actual sign certificate or tuning witness
is obtained.**

The coordinating `/root` proposed the individual-plaquette correction
in section 1 and its positive value at central plaquettes. The author
computed its complete cross-plaquette drift and the original-source
vector correction in sections 2–4. The original full Ward theorem is
an imported proof; rewriting it as the explicit polynomial correction
below is not claimed as a new Ward theorem. No score credit is claimed.

## 1. A correction outside the action/source class

Keep the original gauge action `A=S_W/4`, full weighted Haar operator
and independent-history kernels from the input Haar certificate theorem.
For exactly the required number of histories put

\[
H(U_1,\ldots,U_r)
=\sum_{j=1}^{r}\sum_p
\left[1-\left(\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2\right)^2\right].
\tag{1}
\]

Every original plaquette and link remains. This is a polynomial of the
individual plaquette traces, not a polynomial of only their total action.
For one original plaquette, its four original link derivatives give

\[
\sum_{e,a}X_{e,a}^2
       \frac{\operatorname{tr}_{\mathbf2}U_p}{2}
=-3\frac{\operatorname{tr}_{\mathbf2}U_p}{2},
\tag{2}
\]

\[
\sum_{e,a}\left|X_{e,a}
       \frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right|^2
=1-\left(\frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right)^2.
\tag{3}
\]

Each of the four distinct links contributes one quarter of the right
side in (3). This follows from the original complete quaternion
coordinates and `T_a=-i sigma_a/2`; no representation labels are removed.
The full product rule yields

\[
\sum_{e,a}X_{e,a}^2
\left[1-\left(\frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right)^2\right]
=8\left(\frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right)^2-2.
\tag{4}
\]

Since `X A=-sum_p X(tr U_p/2)`, the complete correction is

\[
\boxed{\begin{aligned}
\mathcal L_{\beta,r}H
={}&\sum_{j,p}\left[
8\left(\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2\right)^2-2\right]\\
&-2\beta\sum_{j,e,a}\sum_{p,q}
\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2
\left(X_{(j,e,a)}\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2\right)
\left(X_{(j,e,a)}\frac{\operatorname{tr}_{\mathbf2}U_{j,q}}2\right).
\end{aligned}}
\tag{5}
\]

The ordered `p,q` sum includes both diagonal terms and every pair of
plaquettes sharing an original link. Terms on disjoint link supports
are exactly zero, not deleted by an independence assumption. In
particular the diagonal part is

\[
-2\beta\sum_{j,p}
\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2
\left[1-\left(\frac{\operatorname{tr}_{\mathbf2}U_{j,p}}2\right)^2\right].
\tag{6}
\]

The off-diagonal terms in (5) remain; no sign for them is established.

At any configuration with every plaquette central, all first trace
derivatives vanish and every squared trace in (5) is one. Consequently

\[
\boxed{\mathcal L_{\beta,r}H=36rN^4>0.}
\tag{7}
\]

This includes the balanced central field in the companion obstruction
note and explicitly escapes that note's correction class. At `N=36`,
the exact values in (7) are `120932352` for two histories and
`241864704` for four histories.

Equation (7) is a local repair of a necessary all-configuration
condition. The complete identity
`integral exp(-beta A_r) L_beta,r H=0` still holds. The correction in
(1) does not supply the sign of the actual physical kernel.

## 2. A polynomial vector correction from the complete original variation

Use the source's original `ell_1,ell_2`, its canonical Berezin measure,
and its full localized odd variation. For an original link `e=(x,mu)`,
write the complete raw link insertion directly as

\[
\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
\left[
\mathbf1_{x_0=t}\gamma_\mu\lambda_x^a
+\mathbf1_{(x+\mu)_0=t}
  (\operatorname{Ad}U_{x\mu})^{ab}
      \gamma_\mu\lambda_{x+\mu}^b
\right]\chi(0)^T.
\tag{8}
\]

This is a complete two-Majorana Berezin polynomial, including the full
minor and every source row. Both endpoints and their original adjoint
transport occur. The indicators are the original localization of the
spinor parameter on time slice `t`, with the original continuation if
a seam is encountered. At `t=N/3`, `N>=36`, these selected endpoints
and all varied links are separated from the original probe support.

The exact raw identity before the gauge integral is

\[
\boxed{\begin{aligned}
&\widehat s_i(U)+\widehat b_i(U)+m\widehat c_i(U)\\
&=-\frac{g^2}{2}\sum_{e=(x,\mu),a}
\left[X_{e,a}-\beta(X_{e,a}A)\right]
\ell_i\!\left(
\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
\left[
\mathbf1_{x_0=t}\gamma_\mu\lambda_x^a
+\mathbf1_{(x+\mu)_0=t}
 (\operatorname{Ad}U_{x\mu})^{ab}
     \gamma_\mu\lambda_{x+\mu}^b
\right]\chi(0)^T\right).
\end{aligned}}
\tag{9}
\]

The notation `widehat b_i(U)` in (9) is the complete original
`B_0` Berezin coefficient, with its point-split cubic term retained.
It is distinct from its full gauge integral. Equation (9) is not the
incorrect assertion that the left side vanishes at fixed gauge field.

To prove (9), apply the full original variation with
`xi_x=e_alpha 1_(x_0=t)` before gauge integration. Its link divergence
is zero, and ordinary weighted Haar differentiation gives

\[
\sum_{e,a}\left[X_{e,a}-\beta(X_{e,a}A)\right]
\int d_C\lambda\,e^{-S_f}
v^a_{e}[\xi]\chi(0)^T
=-\int d_C\lambda\,e^{-S_f}
(Q_\xi S_{\rm total})\,\chi(0)^T.
\tag{10}
\]

The integrated fermionic derivative has been used exactly, with every
left derivative and its original order. The complete source contact
`Q_xi chi(0)` is zero by the actual separation, not by removing a term
at coincident support. The original formula for `Q_xi S_total` turns
the right side into `-e_alpha^T C` times the left side of (9), divided
by `g`. The coefficient of `xi` in `v` is `g/2` times (8) with the
original `C gamma_mu` factor. The full identity
`(C gamma_mu)^T=C gamma_mu` and the original two trace functionals
then give precisely the sign and factor `-g^2/2` in (9).

Differentiating the entire integrand in (8) is essential. It gives the
derivative of both complete rows and the term

\[
-\frac12\int d_C\lambda\,e^{-S_f}
\left[\lambda^TC(X_{e,a}D_W)\lambda\right]
\left[
\mathbf1_{x_0=t}\gamma_\mu\lambda_x^a
+\mathbf1_{(x+\mu)_0=t}
 (\operatorname{Ad}U_{x\mu})^{ab}
       \gamma_\mu\lambda_{x+\mu}^b
\right]\chi(0)^T.
\tag{11}
\]

The even bilinear has been moved without a Grassmann sign. Equation
(11) retains all four original Majorana positions; the summed
adjoint-transport divergence is the original exact zero, while the
`X D_W` contribution is not zero. It is the full point-split cubic
variation contracted with the original probe. The original Wilson,
product, Bianchi and force terms remain inside `b_i` in (9).

## 3. Exact numerator correction and the surviving signed remainder

For two independent histories `(U,V)`, choose the vector correction
supported in the first history. Its component at the original link
`e=(x,mu)` and color `a` is

\[
\begin{aligned}
H_{(1,e,a)}(U,V)=\frac{g^2}{2}\Bigg[&
\widehat\tau_1(V)\,\ell_2\!\left(
\int d_C\lambda\,e^{-S_f(U)}
\left[\mathbf1_{x_0=t}\gamma_\mu\lambda_x^a
+\mathbf1_{(x+\mu)_0=t}(\operatorname{Ad}U_{x\mu})^{ab}
      \gamma_\mu\lambda_{x+\mu}^b\right]\chi(0)^T\right)\\
-&\widehat\tau_2(V)\,\ell_1\!\left(
\int d_C\lambda\,e^{-S_f(U)}
\left[\mathbf1_{x_0=t}\gamma_\mu\lambda_x^a
+\mathbf1_{(x+\mu)_0=t}(\operatorname{Ad}U_{x\mu})^{ab}
      \gamma_\mu\lambda_{x+\mu}^b\right]\chi(0)^T\right)
\Bigg],\\
H_{(2,e,a)}(U,V)={}&0.
\end{aligned}
\tag{12}
\]

Zero components in the second history mean that this correction
differentiates only the first factor. Both full gauge and Majorana
integrations still occur independently in every product. Every
component in (12) is a finite polynomial; no physical inverse or
fieldwise Pfaffian division is used.

If the original Clifford frame gives complex raw coefficients, the
identities hold for the complete complex polynomials and hence for
their real and imaginary parts separately. The real certificate uses
the real part of (12)–(13), exactly as in the input Haar theorem, with
the original zero-imaginary-integral justification retained. No source
component is removed by that scalar reality step.

Substitution of (9), with the original order of all products, gives

\[
\boxed{\begin{aligned}
K_P(U,V)
&+\sum_{j,e,a}\left[
 X_{(j,e,a)}H_{(j,e,a)}
-\beta(X_{(j,e,a)}A_2)H_{(j,e,a)}\right]\\
&=mK_\delta(U,V)
 +\widehat b_1(U)\widehat\tau_2(V)
 -\widehat b_2(U)\widehat\tau_1(V).
\end{aligned}}
\tag{13}
\]

In detail, after moving the right side to the left, the source terms
are exactly

\[
(\widehat s_2+\widehat b_2+m\widehat c_2)(U)
   \widehat\tau_1(V)
-(\widehat s_1+\widehat b_1+m\widehat c_1)(U)
   \widehat\tau_2(V),
\tag{14}
\]

and (9) cancels (14) against the displayed divergence in (13).

Equation (13) explicitly instantiates the general vector correction
from the input Haar theorem with the actual complete physical sources.
It retains the whole signed defect numerator. No sign has been proved
for that remainder, so it is not a positive certificate. Adding an
explicit multiple of the scalar correction (1) adds the full
expression (5) to the right side of (13); it does not remove the
`b_i` term or its point-split cubic contribution.

The four-history residual uses independent copies of (13) on
`(U_1,U_2)` and `(U_3,U_4)`. Replacing one copy at a time is exact:
the first correction is multiplied by `-K_P(U_3,U_4)`, and the second
by the negative of the complete right side of (13) on `(U_1,U_2)`.
The corrected residual is exactly

\[
\begin{aligned}
&(\eta/N)^2K_\delta(U_1,U_2)K_\delta(U_3,U_4)\\
&-\left[mK_\delta(U_1,U_2)
 +\widehat b_1(U_1)\widehat\tau_2(U_2)
 -\widehat b_2(U_1)\widehat\tau_1(U_2)\right]\\
&\qquad\times\left[mK_\delta(U_3,U_4)
 +\widehat b_1(U_3)\widehat\tau_2(U_4)
 -\widehat b_2(U_3)\widehat\tau_1(U_4)\right].
\end{aligned}
\tag{15}
\]

No same-history square appears. The remaining expression in (15) has
no established sign either.

## 4. Complete parameter derivatives and normalization

All statements above are identities of raw polynomials. Their
original gauge integrals are the original raw amplitudes, and the
original physical partition is still the common `Z_N>0`. For every
normalized readout the full mass derivative is exactly

\[
\partial_m\frac{\widehat c_i}{Z_N}
=\frac{\partial_m\widehat c_i}{Z_N}
 -\frac{\widehat c_i\,\partial_m Z_N}{Z_N^2},
\tag{16}
\]

with identical formulas for `s_i,tau_i,b_i` and for the coupling
derivative. Every mass derivative of a raw insertion includes the
full `-Sigma` insertion from the source theorem; the complete cubic
sink remains in a differentiated `b_i`.

At fixed beta, differentiating the full right side of (13) includes
`K_delta+m partial_m K_delta` and both differentiated factors of each
defect product. At fixed mass, the complete derivative of its vector
correction is

\[
\begin{aligned}
\partial_\beta\sum_{j,e,a}
\left[XH-\beta(XA_2)H\right]
={}&\sum_{j,e,a}
\left[X(\partial_\beta H)
 -\beta(XA_2)(\partial_\beta H)\right]\\
&-\sum_{j,e,a}(XA_2)H.
\end{aligned}
\tag{17}
\]

In this equation each `X,H` has its original `j,e,a` index from (12).
The factor `g^2/2=2/beta` in (12) is differentiated, and the explicit
`g^2/4` cubic coefficient in `B_0` is differentiated. Neither is
frozen. The original gauge integral also differentiates its complete
Boltzmann factor. The physical quotient `P/widehat delta` cancels
the same partition power exactly; no replacement normalization is
introduced.

## 5. Why the canonical gap has not supplied the missing sign

The exact electric mark contains

\[
\frac1\beta\{D_i^a,vF_\kappa[\lambda^a]\}
=\frac2\beta vF_\kappa[\lambda^a]D_i^a
 +\frac1\beta D_i^a\bigl(vF_\kappa[\lambda^a]\bigr).
\tag{18}
\]

The complete coefficient derivative in the last term is

\[
D_i^a\bigl(vF_\kappa[\lambda^a]\bigr)
=v(D_i^a\log v)F_\kappa[\lambda^a]
 +vD_i^aF_\kappa[\lambda^a].
\tag{19}
\]

The first term contains the full spatial Wilson gauge force. The
second contains the complete coherent-density derivative and its
original fermionic orderings and cubic terms. Neither term has been
set to zero. The original gap gives only

\[
1-6\kappa=\frac{1+m}{4+m}
\ge\frac{2591}{10367}>0,
\qquad
\|B^{-1}\|\le\frac{4+m}{1+m}
\le\frac{10367}{2591}.
\tag{20}
\]

The previously proved complete gauge-density bound is
`|D_i^a log v|<=4 beta`. Its contribution to (18) therefore has no
small factor `6 kappa`; the `1/beta` is canceled by this gauge score.
For the canonical density itself, the imported complete bound is

\[
\left\|F^{-1/2}(D_i^aF)F^{-1/2}\right\|
\le\frac{12}{1+m},
\tag{20a}
\]

with every pairing term included. Equation (20a) bounds the density
derivative, not an arbitrary marked derivative
`D_i^a F_kappa[lambda^a]`; its complete source orderings must still be
used as in (18)–(19). These absolute bounds do not assign the real
mixed electric/magnetic derivative a sign or order the two diagonal
derivative readouts.

The precise surviving physical question remains whether the complete
actual readout

\[
-\partial_0^c\langle\chi^E,\chi^E\rangle_t
 +\partial_0^c\langle\chi^B,\chi^B\rangle_t
\tag{21}
\]

is nonnegative on a usable actual search domain, or whether another
full-source argument proves an admissible sufficiently small residual.
Neither (5), (13), (15), nor the gap (20) proves that claim. No actual
sign supplier for score `40.45` has been obtained.

## Verification and source scope

The accompanying checker evaluates the original quaternion first and
second derivatives on every link of complete period-three fixtures,
keeps every cross-plaquette drift term and independent history, checks
the full four-spinor trace signs in (9), the two-/four-history algebra,
and the complete parameter derivative formulas. The period-three
fixtures check local algebra and are not the physical B08 cutoff.
No physical Wilson–Majorana integral is numerically evaluated.

The command actually run was
`python3 -I -B /workspace/scratch/b6160f8cb825/signal454-sign/verify_constructive_haar_ward_attempt.py --source-root /workspace/scratch/b6160f8cb825/susy-live --output /workspace/scratch/b6160f8cb825/signal454-sign/constructive_haar_ward_checks.json`.
It passed all four grouped exact checks on the first run. The four
complete gauge fixtures have 1296 links and 1944 original plaquettes
in total; their off-diagonal drift contributions include both signs.
These fixture counts are not a claim to have evaluated an actual
`N=36` physical integral.

The source paths at the stated task input are:

1. `b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md`:
   complete gauge-divergence calculus and history definitions.
2. `b08_running_domain/signal/sources/current_and_ward.md`:
   original full odd variation, its zero divergence, every cubic term
   and all contacts.
3. `b08_running_mass_20261128/thermal_mass_sign/sources/original_condition.md`:
   original `ell_i`, separated Ward statement and raw mass response.
4. `b08_running_domain/response/polynomial_full_current_response.md`:
   complete canonical electric mark, gauge-density bounds and
   normalization derivatives.

All are relative to `n1/research/cliff40_20261126/15/`. A separate
internal AI whole-proof review is requested from `/root/scope_454`.
