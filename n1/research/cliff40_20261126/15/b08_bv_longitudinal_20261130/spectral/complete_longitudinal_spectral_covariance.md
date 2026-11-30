# Complete longitudinal antisymmetrization at the actual current scale

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/longitudinal_rows.
Input: PR #239, commit af8a1738822ea8644907c49dd702af12c2b6bfbd,
tree 79076ace0d981f7d9a7781f6158e2f14146f4d9a.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.

**Result.** Antisymmetrization of the complete original response rows gives
the nonsingular, actual-current-normalized signed kernel (4). The
companion physical parity theorem converts it into all four sign
channels (8), without a spinor-coordinate reduction or loss of a
momentum orbit. Equations (10)–(13) identify the exact signed covariance
and electric mean that would respectively supply an endpoint sign and a
determinant margin. The polynomial-history mismatch remains the different
signed covariance (16). Neither covariance nor the mean is assigned a
sign on the prescribed physical family. No endpoint bracket, positive
determinant margin, admissible small-ratio sequence, or new completion
credit is claimed. The reviewed value remains \(1011/25=40.44\).

## 1. Complete original rows and both thermal arcs

The original family is

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The readouts, Pfaffian polynomials and complete sources have their
meanings in [the original condition][condition] and [the original
current theorem][ward]. In particular
\(T_\chi=T_{\chi^E}+T_{\chi^B}\). Both temporal electric halves,
all four spinor outputs, the full canonical density, all clovers and
the two original source orders remain inside these marks. All Wilson,
source and cubic contacts remain inside the original Ward readouts.
Neither a background inverse nor an absolute Pfaffian is substituted.

Initially use the inherited simultaneous transfer/translation basis.
Each complete transition has \(p_r=p_s\); the two histories have
independent common momenta \(p_1,p_2\). For
\(\lambda_r>\lambda_s>0\), the inherited energy is
\(E_{rs}=\log(\lambda_r/\lambda_s)\). Both original arc weights are

\[
\begin{aligned}
\lambda_r^{N-t-2}\lambda_s^{t-2}
 +\lambda_s^{N-t-2}\lambda_r^{t-2}
 &=2(\lambda_r\lambda_s)^{(N-4)/2}\cosh(tE_{rs}/2),\\
\lambda_r^{N-t-2}\lambda_s^{t-2}
 -\lambda_s^{N-t-2}\lambda_r^{t-2}
 &=2(\lambda_r\lambda_s)^{(N-4)/2}\sinh(tE_{rs}/2).
\end{aligned}
\tag{2}
\]

The [complete spectral and momentum formulas][momentum] give

\[
\begin{aligned}
G_+=-\partial_0^cc_2
={}&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2,\\
\partial_0^cc_1
={}&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle,\\
\tau_1
={}&-\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger
\langle r|T_{\chi^E}|s\rangle\right],\\
\tau_2
={}&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right].
\end{aligned}
\tag{3}
\]

These are the original centered derivatives with the exact
\(\sinh E_{rs}\), without a gap cutoff. The inherited neighboring-time
full-source trace bounds justify the complete sums, their polarizations
and independent products. The inherited strict Wronskian theorem gives
\(Z_N,c_2,G_+,W>0\), with
\(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2\).

## 2. Antisymmetrization before any estimate

Multiply (3) in
\(P/Z_N^2=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2\).
Exchange the two **complete independent** histories in the second
product and average with the exchanged expression. Division only by
the actual global current signal gives

\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
\frac{2(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}
 {N^6Z_N^2c_2^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}
\cosh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
\\
&\quad\times\Bigg\{
\tanh(tE_{r_1s_1}/2)
\Bigg[
\|\langle r_1|T_\chi|s_1\rangle\|^2
\operatorname{Re}\!\left[
\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_{\chi^E}|s_2\rangle\right]
\\
&\hspace{65pt}-
\operatorname{Re}\!\left[
\langle r_1|T_\chi|s_1\rangle^\dagger
\langle r_1|T_{\chi^E}|s_1\rangle\right]
\left[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right]\Bigg]
\\
&\qquad+
\tanh(tE_{r_2s_2}/2)
\Bigg[
\|\langle r_2|T_\chi|s_2\rangle\|^2
\operatorname{Re}\!\left[
\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
\langle r_1|T_{\chi^E}|s_1\rangle\right]
\\
&\hspace{65pt}-
\operatorname{Re}\!\left[
\langle r_2|T_\chi|s_2\rangle^\dagger
\langle r_2|T_{\chi^E}|s_2\rangle\right]
\left[\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
\langle r_1|T_\chi|s_1\rangle\right]\Bigg]\Bigg\}.
\end{aligned}
\tag{4}
\]

Every contraction is a complete spinor contraction. Equation (4)
contains no division by a transition norm and is nonsingular when a
current matrix element vanishes or a gap tends to zero. It retains the
two independent sums rather than matched transitions.

The positive weights associated with the original \(c_2\), before
derivative reweighting, are exactly

\[
\begin{gathered}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
       \cosh(tE_{rs}/2)\|\langle r|T_\chi|s\rangle\|^2}
 {N^3Z_Nc_2},\qquad \lambda_r>\lambda_s,\\
\frac{\lambda_r^{N-4}\|\langle r|T_\chi|s\rangle\|^2}
 {N^3Z_Nc_2},\qquad \lambda_r=\lambda_s.
\end{gathered}
\tag{5}
\]

Sum the first line over all unordered unequal-eigenvalue transitions,
and the second line over every ordered equal-eigenvalue pair, including
all degeneracies and common momenta. The sum is exactly one by the
[original full-current spectral formula][wronskian]. Thus (4) is a
complete two-current-weight expression at the original physical scale.
The equal-eigenvalue part remains in the denominator; its derivative
multiplier is exactly zero. All derivative multipliers are
\(\sinh E_{rs}\) and \(\sinh E_{rs}\tanh(tE_{rs}/2)\). No singular
\(\coth\) is required to define the primary normalized formula.

The exact thermal sum/difference decomposition of the two terms is

\[
\begin{aligned}
2\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
&=\sinh\!\left(\frac t2(E_{r_1s_1}+E_{r_2s_2})\right)
 +\sinh\!\left(\frac t2(E_{r_1s_1}-E_{r_2s_2})\right),\\
2\sinh(tE_{r_2s_2}/2)\cosh(tE_{r_1s_1}/2)
&=\sinh\!\left(\frac t2(E_{r_1s_1}+E_{r_2s_2})\right)
 -\sinh\!\left(\frac t2(E_{r_1s_1}-E_{r_2s_2})\right).
\end{aligned}
\tag{6}
\]

In a general common-momentum basis the gamma-zero and ordinary rows
need not be scalar multiples transition by transition. Their completely
retained same-transition difference is

\[
\begin{aligned}
&\|\langle r|T_\chi|s\rangle\|^2
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right]\\
&\quad-
\left[\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\right]
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger
\langle r|T_{\chi^E}|s\rangle\right].
\end{aligned}
\tag{7}
\]

Neither an unweighted Haar identity nor \(P=0\) sets (7) to zero.
Its different treatment below follows from an actual physical symmetry.

## 3. Complete physical parity resolution and the sign test

The [companion full parity theorem][parity] constructs canonical spatial
inversion on the gauge and full fermion Hilbert space. It commutes with
the original transfer and transforms each complete mark by \(i\gamma_0\).
It supplies a complete joint transfer/parity basis over all paired
momentum orbits. Generic \(p\) and \(-p\) are combined within their full
orbit; simultaneous generic-momentum and parity labels are not assumed.
All parity classes, state degeneracies and both complete histories
remain. The physical trace and (3)–(5) are unchanged by this basis change.

In that basis the complete current and electric matrix element of a
nonzero transition have the same gamma-zero eigenvalue, \(+1\) or \(-1\).
The full ratio
\[
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
             \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2}
\]
therefore takes those values, and (7) is zero in this basis. Its
contribution in the original fixed-momentum basis is redistributed
into the mixed parity terms below; no integrated contribution is removed.

The parity-specialized formula is the double sum over all independent
full parity-basis transitions with coefficient
\[
\frac{2(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}
       \sinh E_{r_1s_1}\sinh E_{r_2s_2}}
 {N^6Z_N^2c_2^2}
\]
times the following factor (8) times the complete determinant (9):
\[
\begin{aligned}
&\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
\frac{\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
      \langle r_2|T_\chi|s_2\rangle}
     {\|\langle r_2|T_\chi|s_2\rangle\|^2}\\
&\quad-
\sinh(tE_{r_2s_2}/2)\cosh(tE_{r_1s_1}/2)
\frac{\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
      \langle r_1|T_\chi|s_1\rangle}
     {\|\langle r_1|T_\chi|s_1\rangle\|^2}.
\end{aligned}
\tag{8}
\]

| Gamma-zero eigenvalue, first history | Gamma-zero eigenvalue, second history | Exact factor (8) |
|---|---|---|
| \(+1\) | \(+1\) | \(\sinh[\tfrac t2(E_{r_1s_1}-E_{r_2s_2})]\) |
| \(-1\) | \(-1\) | \(-\sinh[\tfrac t2(E_{r_1s_1}-E_{r_2s_2})]\) |
| \(+1\) | \(-1\) | \(-\sinh[\tfrac t2(E_{r_1s_1}+E_{r_2s_2})]\) |
| \(-1\) | \(+1\) | \(\sinh[\tfrac t2(E_{r_1s_1}+E_{r_2s_2})]\) |

\[
\begin{aligned}
&\|\langle r_1|T_\chi|s_1\rangle\|^2
\operatorname{Re}\!\left[
\langle r_2|T_\chi|s_2\rangle^\dagger
\langle r_2|T_{\chi^E}|s_2\rangle\right]\\
&\quad-
\|\langle r_2|T_\chi|s_2\rangle\|^2
\operatorname{Re}\!\left[
\langle r_1|T_\chi|s_1\rangle^\dagger
\langle r_1|T_{\chi^E}|s_1\rangle\right].
\end{aligned}
\tag{9}
\]

If either current norm is zero, the original nondivided (4) gives zero;
the factored display removes no source term. The ratio
\(\sinh[t(E_{r_1s_1}-E_{r_2s_2})/2]/(E_{r_1s_1}-E_{r_2s_2})\)
is positive, with continuous value \(t/2\) at equality. The two
equal-parity channels multiply this ratio by the opposite signs in
the table. Neither channel thereby signs (9). For opposite parity
the sum factor remains, including at equal
positive gaps. A pure gap ordering therefore does not sign the physical
numerator. The missing signed pairing is exactly (8) times (9), with
every parity channel retained and normalized by the original (5).
No occupied physical pairing is assigned either sign here.

## 4. Exact covariance and determinant at the same physical mass

An auxiliary probability law assigns each complete positive-gap
transition the positive weight
\[
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
\sinh E_{rs}\sinh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2}
 {N^3Z_NG_+}.
\tag{10}
\]

Their sum is one by (3). This derivative-current law only expresses
signed means; physical normalization remains \(c_2\), including its
equal-eigenvalue part. Covariance here means the complete weighted mixed
sum minus the product of the two complete weighted sums, all with (10).
A zero current matrix element has zero weight and zero complete mixed
contractions; ratios involving it can be assigned zero for this
interpretation. Equation (4) remains the nondivided definition.

Before the parity basis change, adding and subtracting the complete
mixed mean in (3) gives exactly
\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
             \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
                     \langle r|T_{\chi^E}|s\rangle]}
     {\|\langle r|T_\chi|s\rangle\|^2}\right)
\\
&+\frac{G_+}{c_2^2}
\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\\
&\quad\times\Bigg\{
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right]
-\frac{
[\langle r|T_\chi|s\rangle^\dagger\gamma_0\langle r|T_\chi|s\rangle]
\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
\langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
\Bigg\}.
\end{aligned}
\tag{11}
\]

This retains the whole same-transition term (7). Its means and mixed
means are absolutely integrable:
\(|\langle r|T_\chi|s\rangle^\dagger\gamma_0\langle r|T_\chi|s\rangle|
\le\|\langle r|T_\chi|s\rangle\|^2\), and the two complete electric
mixed products are bounded by the product of complete spinor norms.
Multiplication by (10) therefore leaves sums controlled by the inherited
neighboring-time full-current and electric-source traces. This proves
integrability, not a uniform small covariance estimate. No lower
spectral gap or separate second-moment estimate is assumed.

After the **complete** physical parity resolution, (7) vanishes
transition by transition, giving
\[
\boxed{\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
             \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
                     \langle r|T_{\chi^E}|s\rangle]}
     {\|\langle r|T_\chi|s\rangle\|^2}\right).
\end{aligned}}
\tag{12}
\]

All full parity-basis transitions contribute to this covariance. It is
not computed by assigning parity labels to generic-momentum entries.
The local term in (11) has been redistributed by a complete unitary
basis change; equality of the total follows from (4) and the companion
theorem.

The complete mean of the second argument in (12) is
\[
\begin{aligned}
\frac{A+C}{G_+}
={}&\sum_{\lambda_r>\lambda_s}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
\sinh E_{rs}\sinh(tE_{rs}/2)}{N^3Z_NG_+}
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger
\langle r|T_{\chi^E}|s\rangle\right],\\
\delta
={}&\frac{W(A+C)}{G_+}+\frac{c_1P}{Z_N^2G_+},\\
P=0\quad\Longrightarrow\quad
\frac{\widehat\delta}{(Z_Nc_2)^2}
={}&\frac{W}{c_2^2}\frac{A+C}{G_+}.
\end{aligned}
\tag{13}
\]

Here \(A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t\) and
\(C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\)
are the inherited complete derivative forms. The sum is over all
complete parity-basis states. The second line follows by solving the
original numerator relation for \(\tau_2\) and using
\(\tau_1=-(A+C)\).

An actual endpoint sign is a sign of (12) at that same mass.
Determinant exclusion at a possible zero requires the corresponding
mean in (13) to be nonzero; a quantitative positive margin requires
a lower bound for the full right side. Positivity of a sector norm
supplies neither signed quantity. Away from a zero, the second line of
(13) retains the same covariance through the complete \(P\), so the
original small-ratio problem also keeps that signed pairing.

## 5. The polynomial history mismatch is a different signed covariance

Keep equation (5) of the [inherited polynomial search][polynomial].
Antisymmetrizing its full-current residual and dividing only by \(c_2^2\)
gives exactly
\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
\frac{2(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}
 {N^6Z_N^2c_2^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}
\\
&\quad\times e^{-80N^3}
[(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2]
\\
&\quad\times\Bigg\{
\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
\|\langle r_1|T_\chi|s_1\rangle\|^2
[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
 \langle r_2|T_\chi|s_2\rangle]
\\
&\qquad-
\sinh(tE_{r_2s_2}/2)\cosh(tE_{r_1s_1}/2)
\|\langle r_2|T_\chi|s_2\rangle\|^2
[\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
 \langle r_1|T_\chi|s_1\rangle]\Bigg\}.
\end{aligned}
\tag{14}
\]

Both polynomial factors and the actual gamma-zero weight remain.
Exchange histories in the second half to recover the inherited
unsymmetrized expression. In the parity basis it contains all four
factors (8), multiplied by the complete two-current norms and the
displayed polynomial difference. The exact identity
\[
(\lambda_r-\lambda_s)^2
=4\lambda_r\lambda_s\sinh^2(E_{rs}/2)
\tag{15}
\]
shows that ordering the gaps alone does not order this polynomial:
\(\lambda_r\lambda_s\) depends on the actual transition. No occupied
physical ordering or nonzero value is asserted.

With the complete derivative-current weights (10), expression (14) is
exactly
\[
\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
             \langle r|T_\chi|s\rangle}
     {\|\langle r|T_\chi|s\rangle\|^2},\
e^{-80N^3}(\lambda_r-\lambda_s)^2\right).
\tag{16}
\]

Unlike (12), (16) already holds in the original common-momentum basis:
the replaced source is the full current and has no electric
same-transition defect. Boundedness of the full transfer at each fixed
regulator and the inherited traces make its mixed mean finite. No new
absolute polynomial norm estimate is used. The original \(P=0\)
sets the electric covariance (12) to zero in the complete parity
basis; it does not set the polynomial covariance (16) to zero.

## 6. Acceptance test and finite verification scope

The original same-mass longitudinal identity remains
\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2.
\tag{17}
\]

No signed value of (12) or (17) at either admissible endpoint is
obtained. For the optional cap endpoints, the unevaluated pair remains
\[
\begin{aligned}
[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2]_{m=-1/2592}
&<\frac{W(-1/2592)}{2592},\\
[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2]_{m=1/2592}
&>-\frac{W(1/2592)}{2592}.
\end{aligned}
\tag{18}
\]

Every identity is at one and the same \(N,g_N,m\). On the original
regular set the unchanged alternative is
\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1},\qquad
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0.
\tag{19}
\]

No sequence satisfying (19), and no admissible common-zero order
comparison, is established. The [full mass response][response] keeps
every Pfaffian coefficient on singular charts and every source,
density and cubic contact. The [scalar Ward contact][contact] still
cancels the bare Wronskian term in the proposed mass-monotonicity
argument. The direct Ward lane, ledger and original criterion are
unchanged.

The companion verifier is one joined exact algebra check. It checks
both arcs for even and odd admitted periods, generic complete-contraction
antisymmetrization, all four parity sign factors, the actual-c2
conversion including zero-gap normalization, the generic covariance
defect, the independent polynomial-history mismatch and determinant
relation. Symbols in that program stand for complete contractions.
It assigns no physical spectrum, source coefficient or integrated
sign and expands no physical spinor coordinates. These finite checks
support the displayed algebra; they neither prove the separate physical
parity implementation nor evaluate the missing signed moment.
The source registry pins every inherited input to the af8a1738 tree.
The companion parity theorem is separately authored and reviewed.

[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[ward]: ../../b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md
[momentum]: ../../b08_bv_momentum_gram_20261129/signed/complete_momentum_signed_ward_relation.md
[wronskian]: ../../b08_bv_momentum_gram_20261129/signed/inputs/physical_current_discrete_wronskian.md
[parity]: ../parity/complete_physical_parity_resolution.md
[polynomial]: ../../b08_bv_variational_20261130/signed/complete_polynomial_trial_signed_search.md
[response]: ../../b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md
[contact]: ../../b08_bv_electric_row_20261129/signed/complete_longitudinal_mass_contact.md

