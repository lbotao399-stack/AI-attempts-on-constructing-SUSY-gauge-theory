# Exact original-current recurrence and a positive determinant reference

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root/same_mass`.
Input: PR239 at `2168fa69d7deaceaffd9c669cf2d49ea534cd650`.
Issue149, task `cliff40-15`, original Wilson–Majorana B08.3.
The complete inside-clover source identity is the distinct contribution
of `/root/signed_source`. Internal AI review is recorded separately.

The new finite identity expresses both original response rows using
neighboring full currents and one complete transported-curvature
source. Its determinant reference is strictly positive throughout the
original signed mass cap. The actual determinant includes a signed
insertion. The new identity does not establish its sign or the
required numerator endpoint. No completion credit is claimed.

## 1. Full finite-time source identity

Retain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N.
\tag{1}
\]

The source notation \(\Phi\), \(\mathcal G^\Phi\), and \(\ell_i\)
is the original notation of the [physical condition][condition]. In
this note \(\Phi\) means exactly the complete transported-curvature
insertion in the last two lines of equation (2) of the
[inside-clover source calculation][source]. It includes every
temporal and spatial term displayed there. It is not a replacement
source, an absolute value, or a selected spinor part.

The physical probe remains the original \(\chi(0)\). At the original
disjoint separation the fermionic equation-of-motion contact in the
source calculation is zero: its Kronecker factor requires the
gluino on the equation-of-motion slice to coincide with the probe's
gluino. The complete clover gauge support does not alter that
Grassmann derivative. At coincident sources the full Pfaffian
polynomial contact from that calculation must instead be retained.

Using the original identity
\(\gamma_0(\chi^E-\chi^B)=2T_0-\gamma_0\chi\), the full
finite-time recurrence is

\[
2\partial_0^cT_0(t)
=(1+m)\chi(t)-\frac{\chi(t+1)+\chi(t-1)}2
+\gamma_0\partial_0^c\chi(t)+\Phi(t).
\tag{2}
\]

Equation (2) is used inside the original complete source integral at
disjoint time. All temporal electric halves, complete clovers,
Majorana coefficients, thermal seams, and original Ward contacts
have the scope stated in the source calculation. No transfer
frequency, inverse gap, or inverse Pfaffian is used to obtain it.

Since the original spinor readouts obey
\(\ell_1(\gamma_0\mathcal G)=\ell_2(\mathcal G)\) and
\(\ell_2(\gamma_0\mathcal G)=\ell_1(\mathcal G)\), applying them
to (2) gives

\[
\begin{aligned}
2\tau_1={}&(1+m)c_1-\frac{c_1(t+1)+c_1(t-1)}2
             +\partial_0^cc_2+\ell_1(\mathcal G^\Phi),\\
2\tau_2={}&(1+m)c_2-\frac{c_2(t+1)+c_2(t-1)}2
             +\partial_0^cc_1+\ell_2(\mathcal G^\Phi).
\end{aligned}
\tag{3}
\]

The unmarked \(c_i\) are evaluated at \(t\). In particular every
quantity in each line is at the same original bare mass, coupling,
partition function, and regulator. Both arcs are still present.

## 2. Exact numerator and determinant before estimating the insertion

Keep the inherited definitions

\[
G_+=-\partial_0^cc_2>0,\qquad
W=c_1\partial_0^cc_1+c_2G_+>0,
\]

\[
\frac P{Z_N^2}=G_+\tau_2+(\partial_0^cc_1)\tau_1,
\qquad
\frac{\widehat\delta}{Z_N^2}=c_1\tau_2-c_2\tau_1.
\]

Substituting (3), the terms
\(G_+\partial_0^cc_1+(\partial_0^cc_1)\partial_0^cc_2\)
cancel exactly. The centered-difference product identity then gives

\[
\boxed{\begin{aligned}
\frac{2P}{Z_N^2}={}&(1+m)W
+\frac12\partial_0^c\bigl[c_2(t)^2-c_1(t)^2\bigr]\\
&+(\partial_0^cc_1)\ell_1(\mathcal G^\Phi)
  +G_+\ell_2(\mathcal G^\Phi).
\end{aligned}}
\tag{4}
\]

Here the centered difference acts on the whole displayed product;
it is not a continuous-time product rule. Explicitly,

\[
\begin{aligned}
&-(\partial_0^cc_1)\frac{c_1(t+1)+c_1(t-1)}2
 -G_+\frac{c_2(t+1)+c_2(t-1)}2\\
&\hspace{15pt}=\frac14\left[
c_2(t+1)^2-c_1(t+1)^2
-c_2(t-1)^2+c_1(t-1)^2\right].
\end{aligned}
\tag{5}
\]

In the determinant the explicit mass term cancels as
\((1+m)c_1c_2-(1+m)c_2c_1=0\). The exact result is

\[
\boxed{\begin{aligned}
\frac{\widehat\delta}{Z_N^2}={}&
\frac14\Bigl\{
[c_2(t)-c_1(t)][c_2(t-1)+c_1(t-1)]\\
&\hspace{28pt}-[c_2(t)+c_1(t)][c_2(t+1)-c_1(t+1)]
\Bigr\}\\
&+\frac12\left[
c_1\ell_2(\mathcal G^\Phi)-c_2\ell_1(\mathcal G^\Phi)
\right].
\end{aligned}}
\tag{6}
\]

The four-current expression in braces is a reference term in an
exact identity. It is evaluated in the original interacting current
law. It is not a free-field current or a bare-reference denominator.
The actual determinant still contains the second line of (6).

## 3. Strict positivity of the full-current determinant reference

The original coherent adjoint and [complete current formulas][current]
give, with no change of sources,

\[
c_2(N-l)=c_2(l),\qquad c_1(N-l)=-c_1(l)
\qquad(2\le l\le N-2).
\tag{7}
\]

The full ordered spectral representation of their sum is

\[
\begin{aligned}
c_2(l)+c_1(l)
={}&\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\p_r=p_s=p}}
\lambda_r^{N-l-2}\lambda_s^{l-2}\\
&\quad\cdot\left[
\|\langle r|T_\chi|s\rangle\|^2
-\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle\right].
\end{aligned}
\tag{8}
\]

This is the complete four-spinor contraction, including every
ordered equal-eigenvalue pair, every common momentum and degeneracy.
The bracket is nonnegative because
\(\gamma_0^\dagger=\gamma_0\) and \(\gamma_0^2=I_4\).
The two reversed terms in the ordered sum recover the original
two thermal arcs. No spinor or momentum sector is omitted.

Insert (7) and (8) in the first term of (6). Take the spectral
weights at the admitted time \(t-1\), exchange the two independent
histories once, and average. Since \(N-2t=t\), the result is

\[
\begin{aligned}
&\frac14\Bigl\{
[c_2(t)-c_1(t)][c_2(t-1)+c_1(t-1)]
-[c_2(t)+c_1(t)][c_2(t+1)-c_1(t+1)]\Bigr\}\\
&=\frac1{8N^6Z_N^2}
\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\p_{r_1}=p_{s_1}=p_1}}
\sum_{\substack{r_2,s_2:\p_{r_2}=p_{s_2}=p_2}}
\lambda_{r_1}^{N-t-1}\lambda_{s_1}^{t-3}
\lambda_{r_2}^{N-t-1}\lambda_{s_2}^{t-3}\\
&\quad\cdot\left[
\|\langle r_1|T_\chi|s_1\rangle\|^2
-\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
 \langle r_1|T_\chi|s_1\rangle\right]\\
&\quad\cdot\left[
\|\langle r_2|T_\chi|s_2\rangle\|^2
-\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
 \langle r_2|T_\chi|s_2\rangle\right]\\
&\quad\cdot\left(
\frac{\lambda_{s_1}}{\lambda_{r_1}}
-\frac{\lambda_{s_2}}{\lambda_{r_2}}\right)
\left[
\left(\frac{\lambda_{s_1}}{\lambda_{r_1}}\right)^t
-\left(\frac{\lambda_{s_2}}{\lambda_{r_2}}\right)^t
\right]>0.
\end{aligned}
\tag{9}
\]

Every summand is nonnegative, since the positive-real function
\(x\mapsto x^t\) is strictly increasing. The original neighboring-time
current bounds make both products in the first line finite. The
positive double sum follows by finite partial sums and monotone
convergence; no inverse-transfer norm or spectral cutoff is assumed.

For strictness, equality would force one common positive ratio
\(\lambda_s/\lambda_r\) on every nonzero weight in (8). Its
time dependence would then be a single exponential. Equation (7)
would make the other full current combination its reflected
exponential, and direct substitution gives
\(c_1\partial_0^cc_1-c_2\partial_0^cc_2=0\). This contradicts
the inherited [strict full-current theorem][strict] \(W>0\).

Interchanging the two signs of \(c_1\) gives a second strictly
positive reference. The sum of the two reference terms is exactly
\(W\). Consequently the reference in (6) satisfies the finite
whole-cap bounds

\[
\boxed{\begin{aligned}
0<&\frac14\Bigl\{
[c_2(t)-c_1(t)][c_2(t-1)+c_1(t-1)]\\
&\hspace{31pt}-[c_2(t)+c_1(t)][c_2(t+1)-c_1(t+1)]
\Bigr\}<W.
\end{aligned}}
\tag{10}
\]

These inequalities concern the reference in an exact determinant
identity. They do not sign its actual insertion remainder.

## 4. Exact positive-endpoint limits at the original current scale

At the fixed endpoint \(m=1/2592\), the separately pinned
[physical frequency theorem][frequency] proves

\[
\frac{c_2(t+j)\pm c_1(t+j)}{c_2(t)\pm c_1(t)}
\longrightarrow\left(\frac{2592}{2593}\right)^j,
\qquad j=-1,1,
\tag{11}
\]

and

\[
\frac W{c_2^2-c_1^2}
\longrightarrow\sinh\log\frac{2593}{2592}
=\frac{5185}{13442112}>0.
\tag{12}
\]

Both complete current combinations are strictly positive eventually.
Their product is \(c_2^2-c_1^2\); multiplying their two exact
ratios proves

\[
\frac{\partial_0^c[c_2(t)^2-c_1(t)^2]}{c_2(t)^2-c_1(t)^2}
\longrightarrow-\sinh\left(2\log\frac{2593}{2592}\right).
\tag{13}
\]

Equations (11)–(13) give both reference limits without an electric
source estimate:

\[
\boxed{\begin{aligned}
&\frac{(1+m)W/2+\partial_0^c[c_2(t)^2-c_1(t)^2]/4}{W}
\longrightarrow\frac{5185}{26884224}>0,\\
&\frac{
[c_2(t)-c_1(t)][c_2(t-1)+c_1(t-1)]
-[c_2(t)+c_1(t)][c_2(t+1)-c_1(t+1)]}{4W}
\longrightarrow\frac12.
\end{aligned}}
\tag{14}
\]

The first line follows from
\(1+m=2593/2592\) and
\(\sinh(2x)=2\sinh x\cosh x\), giving
\([1+m-\cosh\log(1+m)]/2=\sinh\log(1+m)/2\).
The first reference in (4) is therefore strictly positive eventually
at the actual positive endpoint. The second reference was already
strictly positive at every admitted mass by (10).

## 5. Remaining signed physical quantities

The exact original sign condition is now the one-sided inequality

\[
\begin{aligned}
&(\partial_0^cc_1)\ell_1(\mathcal G^\Phi)
 +G_+\ell_2(\mathcal G^\Phi)\\
&\qquad>-(1+m)W
 -\frac12\partial_0^c[c_2(t)^2-c_1(t)^2],
\end{aligned}
\tag{15}
\]

which is exactly equivalent to \(P>0\) at that mass. In particular,
the still unproved physical inequality

\[
\liminf_{\substack{N\to\infty\\3\mid N}}
\frac{(\partial_0^cc_1)\ell_1(\mathcal G^\Phi)
      +G_+\ell_2(\mathcal G^\Phi)}{W}
>-\frac{5185}{13442112}
\tag{16}
\]

would imply an eventual positive endpoint sign by (14).
This needs only a signed insertion bound, not an absolute norm
bound for every insertion component. No value of (16) is asserted.

Likewise the actual determinant is nonzero precisely when the full
right side of (6) is nonzero. A positive determinant is not added
to the original criterion. Both readouts of \(\Phi\) are shared by
(4) and (6); replacing their two signed combinations by independent
maximal errors is unnecessary. The common-mass identity

\[
G_+\frac{\widehat\delta}{Z_N^2}
-c_1\frac P{Z_N^2}=-W\tau_1
\tag{17}
\]

still holds exactly, including on \(P=0\). None of (9), (10), or
(14) bounds \(-\tau_1\) or the actual insertion at such a zero.

The source integral in (15) remains the complete physical
transported-curvature correlation, including its temporal electric
terms. The original coupling, regulator, full Pfaffian, singular
charts, independent histories, and source normalizations are
unchanged. No endpoint supplier, mass bracket, or original
admissible sequence with \(N|P/\widehat\delta|\to0\) has been
constructed. The reviewed score remains \(1011/25\).

## 6. Exact finite verification

`verify_current_recurrence_and_determinant.py` performs two primary
groups. One proves the scalar recurrence algebra, the exact
centered-product coefficients, both determinant references and
their sum, the shared-source elimination, and the rational endpoint
constant. The second uses complete complex four-spinor source arrays
at \(N=36,39,42,45\), with both original arcs, distinct common
momenta, all ordered zero-gap current, and a nonzero electric source
at zero full current. It contracts the insertion obtained from the
full source-vector recurrence, compares both physical rows and both
independent-history products, and checks the complete positive
double-sum identity (9). The fixtures keep positive and negative
mass values. They detect deletion of the reverse arc or the
equal-gap insertion contact.

These are algebraic fixtures, not physical transfer eigenvalues or
a continuous Haar integral. The full-link source identity has its
separate checker in the companion calculation. The all-regulator
sign (10) follows from (7)–(9) and the inherited strict theorem;
the limits use the pinned physical frequency theorem. No formal
proof-assistant certification is claimed.

[source]: ../source/complete_inside_clover_source_identity.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[current]: ../../b08_bv_current_bridge_20261201/signed/full_spinor_determinant_margin.md
[strict]: ../../b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
