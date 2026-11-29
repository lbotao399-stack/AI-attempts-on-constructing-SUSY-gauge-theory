# Exact mass recentering of the complete Wilson block on the same gauge law

26 November 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `joint_ward_flow` agent.
Issue #149, Cliff40-15, Wilson–Majorana / C15, receiving B08 interface.
Input main `aac65b7e7e20d09d761487254c62fb962c06301c`.

## Result and scope

For the actual bare ratio-three Wilson block, at every compact gauge field
and every `|m|<=1/108`, the complete physical Schur operator satisfies

\[
\boxed{\operatorname{Re}D'(m)\ \ge\ \frac{3m}{1+m}\,I.}
\tag{1}
\]

The recentered fine kinetic operator has a nonnegative Hermitian part
which still controls at least one half of the original Wilson quadratic
form. An exact normalized-kernel identity extracts the displayed coarse
mass without changing the fine fluctuation operator, its Pfaffian, the
original source rows or contacts. The normalized conditional gauge law is
identical. The auxiliary recentered kernel contracts the complete existing
source norm at radius two, with output row price strictly below `7/4`;
one full fermionic differential costs at most four.

These statements supply actual constants for a complete bare block; they
are not assumptions on an unknown interacting output. They do not identify
`3m/(1+m)` with the renormalized Ward mass, select a critical trajectory,
bound the full non-Gaussian remainder, or prove next-step membership.
The complete effective density retains every higher field/source degree.

## 1. Pinned physical inputs

Use N15's centered shortest-path average `Q`, its charge compatibility and
thermal signs, and its original Wilson operator. At ratio three,

\[
\begin{gathered}
0\le Q^\dagger Q\le I,\qquad
0\le I-Q^\dagger Q\le54W,\qquad W\ge0,\\
D_W(m)=m+W+\sum_{\mu=0}^{3}\gamma_\mu\nabla_\mu^c,\qquad
L_{\rm op}=D_W(m)+Q^\dagger Q,\\
\operatorname{Re}L_{\rm op}\ge(m+1/54)I,
\qquad D'(m)=3-3QL_{\rm op}^{-1}Q^\dagger.
\end{gathered}
\tag{2}
\]

The first line is exactly N15 Q2–Q4, rewritten as quadratic-form
inequalities. It holds on all compact gauge fields; `Q Q^dagger=I` is
not assumed. On the stated interval the fine gap is at least `1/108`,
so no physical Dirac inverse is needed. All twelve spin/color coordinates
per site remain. The normalized fine Pfaffian is positive on this interval
by the inherited accretive charge-compatible homotopy.

The physical bare fermion kernel, with unchanged fine/coarse charge forms,
is

\[
K(\chi,\lambda;U)=3^{-6V_c}
\exp\left[-\frac32
 (\chi-Q\lambda/\sqrt3)^TC_c(\chi-Q\lambda/\sqrt3)\right],
\qquad\int d_{C_c}\chi\,K=1.
\tag{3}
\]

The complete exterior norm is C10's decomposition norm, equations (1)–(3),
with full spinor row norm and every original source radius. Its Gaussian
estimate is used exactly in that norm, not as a coefficient-sum estimate.
The derivation below needs neither an altered physical spin structure nor
a restricted spinor algebra.

## 2. Nonnegative recentered kinetic form at negative mass

At the **same** original mass and gauge field, the fine expression

\[
D_W(m)-mQ^\dagger Q
=W+\sum_\mu\gamma_\mu\nabla_\mu^c+m(I-Q^\dagger Q)
\tag{4}
\]

has Hermitian part `W+m(I-Q^dagger Q)`. For `-1/108<=m<=0`, (2) gives

\[
\boxed{
W+m(I-Q^\dagger Q)\ge(1+54m)W\ge\tfrac12 W.}
\tag{5}
\]

For `0<=m<=1/108`, its Hermitian part is at least `W`. This is an
inequality for the actual complete operator, not a smooth-field expansion.
Its skew charge form and original adjoint and chiral reality identities
are preserved, because `Q` is real and spin independent.

To derive the output estimate directly, let `chi` now be an arbitrary
ordinary complex test spinor on the full coarse Hilbert space, and set
`psi=L_op^{-1}Q^dagger chi` just within this quadratic-form computation.
The exact identity is

\[
\operatorname{Re}\langle\chi,D'\chi/3\rangle
=\|\chi-Q\psi\|^2
+m\|\psi\|^2+\langle\psi,W\psi\rangle.
\tag{6}
\]

Indeed `L_op psi=Q^dagger chi` gives
`Re<chi,Qpsi>=m||psi||^2+<psi,Wpsi>+||Qpsi||^2`.
Substitution proves (6). Completing the entire square gives

\[
\begin{aligned}
&\operatorname{Re}\langle\chi,
 [D'/3-m/(1+m)]\chi\rangle\\
&=(1+m)\left\|Q\psi-\frac{\chi}{1+m}\right\|^2
+\langle\psi,W\psi\rangle
+m(\|\psi\|^2-\|Q\psi\|^2)\\
&\ge(1+m)\left\|Q\psi-\frac{\chi}{1+m}\right\|^2
+\tfrac12\langle\psi,W\psi\rangle\ge0.
\end{aligned}
\tag{7}
\]

For nonnegative `m`, replace the factor `1/2` by one. Equation (7)
proves (1), including all negative masses in the admitted interval.
The right side retains a concrete kinetic-energy remainder; it does not
replace that remainder by zero when comparing later coarse derivatives.

The value `3m/(1+m)` was already the zero-momentum free mass map in N15.
The new statement here is its **all-compact operator lower bound** and
the complete same-law recentering below. Equality of the interacting
output mass with that free value is not asserted.

## 3. Exact kernel identity, with every scalar factor

Introduce only an auxiliary expression for this identity: a normalized
Gaussian kernel with precision `3/(1+m)` and mean `(1+m)Q lambda/sqrt(3)`:

\[
\begin{aligned}
K_m(\chi,\lambda;U)
={}&\left(\frac3{1+m}\right)^{-6V_c}
\exp\left[-\frac3{2(1+m)}
 \left(\chi-\frac{1+m}{\sqrt3}Q\lambda\right)^TC_c
 \left(\chi-\frac{1+m}{\sqrt3}Q\lambda\right)\right],\\
&\int d_{C_c}\chi\,K_m=1.
\end{aligned}
\tag{8}
\]

The field `chi` and every original source retain their physical values;
there is no change of integration coordinates or rescaling of sources.
The full original joint density obeys the exact identity

\[
\boxed{\begin{aligned}
&K(\chi,\lambda;U)e^{-\lambda^TC_fD_W(m)\lambda/2}\\
&=(1+m)^{-6V_c}
 e^{-\frac{3m}{2(1+m)}\chi^TC_c\chi}
 K_m(\chi,\lambda;U)
 e^{-\frac12\lambda^TC_f[D_W(m)-mQ^\dagger Q]\lambda}.
\end{aligned}}
\tag{9}
\]

To check it, expand the normalized kernel exponent in (8):

\[
-\frac3{2(1+m)}\chi^TC_c\chi
+\sqrt3\chi^TC_cQ\lambda
-\frac{1+m}{2}\lambda^TC_fQ^\dagger Q\lambda.
\tag{10}
\]

Its mixed term is unchanged. The extracted coarse mass restores
`-3 chi^T C_c chi/2`, and its fine quadratic contribution plus (4) is
exactly `-lambda^T C_f L_op lambda/2`. Finally
`(1+m)^(-6V_c)[3/(1+m)]^(-6V_c)=3^(-6V_c)`.
This checks both the exponent and the complete scalar normalization.

Equation (9) remains true after multiplication by any original ordered
source polynomial or the full exponential of an interaction. That
algebraic observation does not prove nonvanishing or an activity estimate
for such an interacting conditional integral. The unconditional bounds
in this note concern the actual bare Gaussian input.

## 4. The full source identity and the identical normalized gauge law

Let `F` contain all prescribed original fine source rows, with odd `eta`
on the left. Exact fine Berezin integration of either side of (9) gives

\[
\begin{aligned}
&3^{-6V_c}\frac{\operatorname{Pf}(C_fL_{\rm op})}
                         {\operatorname{Pf}(C_f)}
\exp\left[-\tfrac12\chi^TC_cD'(m)\chi
+\sqrt3\eta^TF L_{\rm op}^{-1}Q^\dagger\chi
-\tfrac12\eta^TF L_{\rm op}^{-1}C_f^{-1}F^T\eta\right]\\
&=(1+m)^{-6V_c}e^{-\frac{3m}{2(1+m)}\chi^TC_c\chi}
\left(\frac3{1+m}\right)^{-6V_c}
\frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}\\
&\quad\times\exp\left[
-\tfrac12\chi^TC_c\left(D'(m)-\frac{3m}{1+m}I\right)\chi
+\sqrt3\eta^TF L_{\rm op}^{-1}Q^\dagger\chi
-\tfrac12\eta^TF L_{\rm op}^{-1}C_f^{-1}F^T\eta\right].
\end{aligned}
\tag{11}
\]

All coefficients of the terminating exponentials remain. In particular
the physical linear source map and original-source contact are exactly
the same on both sides. There is no inverse of the unblocked physical
Dirac matrix and no division by a coarse physical Pfaffian.

For the actual bare first step, the scalar body is

\[
f_m(U)=3^{-6V_c}
\frac{\operatorname{Pf}(C_fL_{\rm op}(m;U))}{\operatorname{Pf}(C_f)}>0.
\tag{12}
\]

Keep the same normalized original gauge kernel and incoming Wilson gauge
density. The actual conditional gauge law is

\[
\nu_{m,V}(dU)=
\frac{K^{\rm g}(U,V)\rho_0(U)f_m(U)}
 {\int K^{\rm g}(U,V)\rho_0(U)f_m(U)\,dU}\,dU.
\tag{13}
\]

The bare body on the right of (11), before its displayed field-independent
prefactor, equals `(1+m)^(6V_c) f_m(U)`. That scalar cancels exactly from
the numerator and denominator in (13). Hence the recentered representation
uses **the identical conditional gauge law**, at the identical mass.
No comparison to an absolute-Pfaffian or quenched ensemble occurs.

The complete retained/source density can therefore be written as the
displayed coarse mass exponential times the same-law integral of the last
exponential in (11). Every higher degree generated by its logarithm stays
in that exact integral. In the complete negative logarithm, the retained
`chi chi` coefficient with no external source factor has operator

\[
\int\nu_{m,V}(dU)D'(m;U),\qquad
\operatorname{Re}\int\nu_{m,V}(dU)D'(m;U)
\ge\frac{3m}{1+m}I.
\tag{14}
\]

Equation (14) uses only positivity and normalization of this **bare lifted
body law**, which were proved above. It does not assume positivity of the
fully integrated original physical Pfaffian at negative mass or of the
retained physical Gaussian. No assertion of conditional mixing follows.
The mixed `chi eta` and contact `eta eta` coefficients are the negatives
of the averages of their displayed exponent terms in (11); they remain
in the same complete negative logarithm together with all higher degrees.

## 5. Complete source-norm control of the recentered kernel

Apply the existing complete C10 Gaussian row estimate to the normalized
kernel (8), whose covariance is `(1+m)C_c^{-1}/3`. On every real compact
gauge background, for every full coarse polynomial `O` with original
external source radii unchanged,

\[
\left\|\int d_{C_c}\chi\,K_m(\chi,\lambda;U)O(\chi,\eta)\right\|_{2,\rho}
\le
\|O\|_{[2(1+m)+\sqrt{1+m}]/\sqrt3,\rho}
\le\|O\|_{2,\rho}.
\tag{15}
\]

This is a kinematic Gaussian-kernel bound on the complete algebra. It
does not assert a contraction of an unknown normalized interacting measure.
The entire extracted scalar and mass factors in (9) are still paid.
The row price is uniformly strictly below `7/4`, since

\[
1+m\le\frac{109}{108},\qquad
\sqrt{1+m}\le\frac{217}{216},\qquad
\frac{2(1+m)+\sqrt{1+m}}{\sqrt3}
\le\frac{653}{216\sqrt3}<\frac74.
\tag{16}
\]

The two last comparisons follow by squaring positive quantities:
`(217/216)^2-109/108=1/46656` and
`49/16-653^2/(3*216^2)=2243/139968>0`.
Thus the complete fermionic differential obeys the useful fixed price

\[
\left\|\int d\gamma_{(1+m)/3}(\zeta)
 D_\chi O\left(\frac{1+m}{\sqrt3}Q\lambda+\zeta,\eta\right)[v]
\right\|_{2,\rho}
\le4\,\|v\|\,\|O\|_{2,\rho}.
\tag{17}
\]

The coefficient `v` may have all fine, noise and source degrees. Its norm
is the projective tensor norm of the full polynomial and spinor Hilbert
norm, at fine radius two and noise radius `sqrt((1+m)/3)`. To prove (17),
use a full wedge decomposition. For row `f` with source part of size `r`,
the original row size is `2||f||+r` and the substituted price is at most
`(7/4)||f||+r`. Differentiate each row once and sum. Setting
`t_s=(1/4)||f_s||/(2||f_s||+r_s)`, the full product identity gives
`sum_s t_s product_{r!=s}(1-t_r)<=1`. Division by `1/4`, followed by
the decomposition infimum, proves (17) without a degree or dimension loss.

For completeness, the extracted scalar logarithm costs at most
`6/107` per coarse site, since `|log(1+m)|<=log(108/107)<1/107`.
The local extracted mass quadratic has complete radius-two norm at most
`24|3m/(1+m)|<=72/107`. These are local prices, not a volume-independent
bound on the entire multiplying exponential. The relevant mass is retained
exactly rather than treated as an already irrelevant activity.

## 6. Mass derivatives and the complete Ward contact cancel correctly

Differentiate the original **same** mass, keeping fields and `Q` fixed.
The logarithmic derivative of (8) is

\[
\partial_m\log K_m
=\frac{6V_c}{1+m}
+\frac3{2(1+m)^2}\chi^TC_c\chi
-\frac12\lambda^TC_fQ^\dagger Q\lambda.
\tag{18}
\]

The scalar prefactor in (9) contributes `-6V_c/(1+m)`; the extracted
coarse mass contributes `-3 chi^T C_c chi/[2(1+m)^2]`; the residual fine
action contributes `-lambda^T C_f(I-Q^dagger Q)lambda/2`. Their complete
sum is exactly

\[
\boxed{-\tfrac12\lambda^TC_f\lambda,}
\tag{19}
\]

the original mass insertion. Repeated mass derivatives of the exact
identity retain every corresponding contact. Mass-dependent physical
source rows must also be differentiated with their original product rule.

For the original supersymmetry variation `Q_xi`, the scalar `m` is held
fixed and every occurrence of the gauge-dependent `Q(U)` is varied.
The fine compensation `-mQ^dagger Q` in (4) and the added
`mQ^dagger Q` from (10) cancel **before integration**. Their odd variations
therefore cancel as complete polynomials, including their cubic terms.
The extracted coarse mass and changed kernel precision similarly sum back
to the original `3 chi^T C_c chi/2`. Applying the full odd derivation to (9)
is an exact Ward identity with no additional breaking introduced by this
reorganization. It does not assert that the pre-existing physical Wilson
defect is zero. Thermal seam and original source contacts remain unchanged.

## 7. What this removes, and what still blocks B08

The complete bare block now has an explicit all-compact recentered
quadratic lower bound, an exact source-preserving kernel identity, a
positive body with the same normalized gauge law, and a uniform complete
kernel row-radius margin over the entire stated negative-mass interval.
Those facts require no unknown connected-correlation supplier.

The recentered scalar `3m/(1+m)` is **not** an evaluated physical Ward
mass. The true normalized output response includes the complete mass
dependence of (13); differentiating a gauge average also gives its connected
score term. The present inequalities cannot set that term to zero.
The lower bound does not establish a complete next-scale coercive form
relative to the actual coarse links, nor the local source/activity prices
of the non-Gaussian output. Finally, the relevant magnitude grows:
at `m=-1/108` the extracted mass is `-3/107`, outside the incoming interval.
Mass tuning and control of the interacting correction are still necessary.
Neither B08 nor C15 is completed by this bounded result.

## Sources and verification

- [N15 Q2–Q6][n15]: actual average, all-compact Poincare inequality,
  lifted gap and charge-compatible Gaussian integration.
- [Complete C10 exterior norm][norm], equations (1)–(3): unchanged
  polynomial norm and normalized Gaussian row estimate.
- [Canonical complete physical source identity][block], equations (3)–(8).
- [Original full Ward variation][ward], equations (15)–(22).

`verify_complete_mass_recentering.py` verifies the quadratic density
identity and all mass derivative contacts symbolically, checks (7) in an
exact nonnormal full-spin/color matrix fixture, compares the full bordered
source Schur matrices, and checks the stated rational radius constants.
The fixture has 36 fine and 24 coarse coordinates, all four spin and three
color coordinates, and all 36 original fine source generators. Its full
60-by-60 retained/source skew matrices agree, including every source
contact, at `m=-1/108,0,1/108`; their terminating exponentials therefore
agree at every degree. Direct exact Pfaffian elimination verifies the
scalar normalization. Dropping the scalar mass derivative, fine
compensation, changed kernel precision, or crossed average derivatives
is detected.
The finite fixture is labeled auxiliary; the actual all-compact theorem
is proved by (2), (5)–(7), and the exact density identity. No Lean build
or new milestone credit is claimed.

[n15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[norm]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/joint_density_norm.md
[block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
