# Complete momentum sums and the same-mass signed Ward relation

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Input: PR #234, commit `241518db6c7078a89101b7c955c6997ca5dba7c6`,
tree `05b46f992853aaa063f029d7cc6b3f994bc1ae9e`.

**Scope.** This note derives the complete momentum form of the original
signed electric responses and an exact longitudinal Ward-defect formula
for the original numerator. It gives a sufficient comparison involving
the complete electric-minus-magnetic source and the actual current.
The required signed or relative-norm comparison is not established.
No actual numerator endpoint, determinant margin, admissible sequence,
or completion credit is claimed. The reviewed score remains
`1011/25 = 40.44`.

## 1. Original sources, mass, and normalization

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The symbols \(c_i,s_i,\tau_i,b_i,Z_N,P,\widehat\delta\) have their
original meanings in [the condition](inputs/original_condition.md).
In particular \(b_i\) is the readout of the complete mass-independent
operator \(B_0=B-m\chi\), with \(B\) given by equation (19) of
[the full current theorem](inputs/current_and_ward.md). Its product,
Bianchi, force, Wilson, and point-split cubic terms remain. Every
source coefficient is a full Pfaffian polynomial, including on singular
background charts. None of the formulas below divides by a background
Wilson matrix or a Pfaffian.

The original current and Ward identities are

\[
\begin{gathered}
\chi=\chi^E+\chi^B,\qquad
S_0=\gamma_0(\chi^B-\chi^E),\qquad T_0=\gamma_0\chi^E,\\
s_1=\partial_0^c c_2-2\tau_1=-b_1-mc_1,\qquad
s_2=\partial_0^c c_1-2\tau_2=-b_2-mc_2,\\
P=Z_N^2(s_2\tau_1-s_1\tau_2),\qquad
\widehat\delta=Z_N^2\delta
=Z_N^2(c_1\tau_2-c_2\tau_1).
\end{gathered}
\tag{2}
\]

The exact centered difference is
\(\partial_0^c f(t)=[f(t+1)-f(t-1)]/2\). The physical partition
is independent of this separation. The inherited
[common-zero theorem](inputs/original_ward_common_zero_geometry.md)
supplies

\[
Z_N>0,\qquad c_2(t)>0,\qquad
c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\tag{3}
\]

The actual complete-current column has squared Hilbert--Schmidt norm
\(N^3Z_Nc_2(t)\). All relative forms below use this same norm.

## 2. Both thermal images at every common momentum

Use the full physical transfer operator \(T\) and complete marked
operators \(T_\chi,T_{\chi^E},T_{\chi^B}\) of
[the original spectral theorem](inputs/physical_current_discrete_wronskian.md).
The spatial translation operators commute with \(T\) and with each
spatially summed mark. A simultaneous eigenbasis can therefore be
labelled by the transfer eigenvalue \(\lambda_r>0\) and spatial
momentum \(p_r\in(2\pi/N)\mathbb Z_N^3\). Translation of a matrix
element multiplies it by \(\exp[i(p_s-p_r)\cdot x]\); invariance
forces it to vanish unless \(p_r=p_s\). Every possible common
momentum and every state in it remains in the sum.

For an unordered pair with \(\lambda_r>\lambda_s\), use the
inherited transition energy \(E_{rs}=\log(\lambda_r/\lambda_s)>0\).
Its two original arc weights obey

\[
\begin{aligned}
&\lambda_r^{N-t-2}\lambda_s^{t-2}
 +\lambda_s^{N-t-2}\lambda_r^{t-2}
 =2(\lambda_r\lambda_s)^{(N-4)/2}
    \cosh[(N/2-t)E_{rs}],\\
&\lambda_r^{N-t-2}\lambda_s^{t-2}
 -\lambda_s^{N-t-2}\lambda_r^{t-2}
 =2(\lambda_r\lambda_s)^{(N-4)/2}
    \sinh[(N/2-t)E_{rs}].
\end{aligned}
\tag{4}
\]

The coherent adjoint is the inherited
\(T_{\Phi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\Phi_b}\) for
\(\Phi=\chi,\chi^E,\chi^B\). It pairs the ordinary mixed spinor
contraction with its complex conjugate, and the contraction containing
\(\gamma_0\) with minus its complex conjugate. Consequently the
original real electric readouts are exactly

\[
\boxed{\begin{aligned}
\tau_1={}&-\sum_{p\in(2\pi/N)\mathbb Z_N^3}
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\,\sinh[(N/2-t)E_{rs}]\,
\operatorname{Re}\!\left[
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle\right],\\
\tau_2={}&\sum_{p\in(2\pi/N)\mathbb Z_N^3}
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\,\cosh[(N/2-t)E_{rs}]\,
\operatorname{Re}\!\left[
 \langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right].
\end{aligned}}
\tag{5}
\]

These are the full mixed formulas of
[the electric/magnetic derivative theorem](inputs/original_electric_magnetic_derivative_gram.md),
with the translation labels made explicit. The four spinor outputs are
contracted as complete spinors. Equal transfer eigenvalues contribute
their full nonnegative terms to \(c_2\); their centered derivatives
and their contributions to (5) are exactly zero. The factor from the
centered difference is \(\sinh E_{rs}\), never \(E_{rs}\).
Both neighboring thermal traces are finite, which justifies these
complete sums and their real polarization.

For real combinations \(\Phi,\Psi\) of the complete electric and
magnetic currents, the actual-current-normalized real derivative form is

\[
\boxed{\begin{aligned}
\frac{-\partial_0^c\operatorname{Re}\langle\Phi,\Psi\rangle_t}{c_2(t)}
={}&\sum_{p\in(2\pi/N)\mathbb Z_N^3}
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
\sinh E_{rs}\sinh[(N/2-t)E_{rs}]}{N^3Z_Nc_2(t)}\\
&\hspace{20pt}\cdot\operatorname{Re}\!\left[
\langle r|T_\Phi|s\rangle^\dagger
\langle r|T_\Psi|s\rangle\right].
\end{aligned}}
\tag{6}
\]

The brackets in (6) are the original coherent-adjoint thermal pairing
used by that theorem. The denominator is global and physical; no
momentum block is used as a replacement divisor. Its full two-source
Gram is strictly positive by the inherited theorem. A mixed entry of
that Gram can have either sign; positivity alone does not sign (5).

For clarity about products, a subscript \(p\) on a readout in the
next display denotes only the complete contribution of states of
common momentum \(p\) in its original thermal trace. It is an
accounting label, not a modified observable. In particular its
\(c_2\) contribution includes all equal-eigenvalue terms. The
original determinant and numerator have the full double sums

\[
\boxed{\begin{aligned}
\frac{P}{Z_N^2}
&=\sum_{p_1,p_2}
\left[(\partial_0^cc_1)_{p_1}(\tau_1)_{p_2}
      -(\partial_0^cc_2)_{p_1}(\tau_2)_{p_2}\right],\\
\delta
&=\sum_{p_1,p_2}
\left[(c_1)_{p_1}(\tau_2)_{p_2}
      -(c_2)_{p_1}(\tau_1)_{p_2}\right].
\end{aligned}}
\tag{7}
\]

Both \(p_1\) and \(p_2\) range independently over all momenta.
The labels of the two physical gauge/fermion histories likewise
remain independent. Translation invariance within each history
does not equate its momentum with that of the other history.

## 3. Exact same-mass longitudinal Ward-defect relation

Keeping both terms of each original response in (2) gives

\[
\begin{aligned}
\frac{2P}{Z_N^2}
&=-(\partial_0^cc_1)s_1+(\partial_0^cc_2)s_2\\
&=m(c_1\partial_0^cc_1-c_2\partial_0^cc_2)
 +(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\\
\frac{2\widehat\delta}{Z_N^2}
&=c_1\partial_0^cc_1-c_2\partial_0^cc_2+c_1b_2-c_2b_1.
\end{aligned}
\tag{8}
\]

The second formula is inherited; the first isolates the other
component of the same complete Ward defect. Each product in (8)
has independent histories as in (7). All quantities in a displayed
identity have the same \(N,g_N,m\).

In particular, the original feasible numerator-zero set obeys the
implicit equation

\[
\boxed{P=0\quad\Longleftrightarrow\quad
m=-\frac{(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
 {c_1\partial_0^cc_1-c_2\partial_0^cc_2}.}
\tag{9}
\]

The right side is evaluated at that same mass. Its denominator is
strictly positive even at a possible common zero of
\(P,\widehat\delta\). Equation (9) does not evaluate the defect
at a reference mass and move the resulting number to another mass.
The mass cap in (1) implies the necessary bound

\[
\left|(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\right|
\le\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{2592}
\qquad\text{on }P=0.
\tag{10}
\]

Conversely, to sign the numerator at the two cap endpoints it would
suffice to prove the strict inequality in (10) separately at
\(m=-1/2592\) and \(m=1/2592\). Then (8) gives
\(P(-1/2592)<0<P(1/2592)\). No such bound is obtained here.
The original acceptance permits other mass intervals and its original
small-ratio alternative; this sufficient cap-endpoint test adds no
new requirement.

On the original regular set, (8) also gives the exact formula

\[
\boxed{\frac{P}{\widehat\delta}
=\frac{m(c_1\partial_0^cc_1-c_2\partial_0^cc_2)
       +(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
      {c_1\partial_0^cc_1-c_2\partial_0^cc_2+c_1b_2-c_2b_1}.}
\tag{11}
\]

Thus the original admissible small-ratio condition is exactly that
the denominator of (11) is nonzero at the chosen masses and that
\(N\) times the absolute value of (11) tends to zero. No such mass
sequence is produced. Common zeros remain subject to the inherited
vanishing-order criterion; they are not automatically discarded.

## 4. The complete-source Gram comparison on the feasible set

The inherited inverse identities give, on \(P=0\),

\[
\frac{\delta}{c_1\partial_0^cc_1-c_2\partial_0^cc_2}
=\frac{\tau_1}{\partial_0^cc_2}.
\tag{12}
\]

Polarization of the complete derivative form (6), using
\(\chi=\chi^E+\chi^B\), then gives exactly

\[
\boxed{\begin{aligned}
&\frac{\delta}{c_1\partial_0^cc_1-c_2\partial_0^cc_2}-\frac12\\
&\qquad=
\frac{-\partial_0^c\operatorname{Re}
 \langle\chi,\chi^E-\chi^B\rangle_t}
 {2[-\partial_0^cc_2(t)]},\qquad P=0.
\end{aligned}}
\tag{13}
\]

Here \(\chi^E-\chi^B=-\gamma_0S_0\), with both complete current
terms retained. Since \(\gamma_0^\dagger\gamma_0=1\), the full
four-spinor transition norm on the right is also the transition norm
of \(S_0\). Its coherent adjoint is transformed by \(\gamma_0\),
however. We do not identify this positive form with an unmodified
\(\ell_2\) readout using \(S_0\) at both ends.

Cauchy--Schwarz in the full real form (6) proves

\[
\boxed{\begin{aligned}
\left|\frac{\delta}{c_1\partial_0^cc_1-c_2\partial_0^cc_2}
        -\frac12\right|
\le\frac12\sqrt{
\frac{-\partial_0^c
 \langle\chi^E-\chi^B,\chi^E-\chi^B\rangle_t/c_2(t)}
 {-\partial_0^cc_2(t)/c_2(t)}}.
\end{aligned}}
\tag{14}
\]

The inherited strict two-source Gram makes the Cauchy inequality
strict for these two linearly independent real combinations. A
certified ratio strictly smaller than one in (14) would therefore
give the original-current-normalized determinant lower bound

\[
\boxed{\begin{aligned}
\frac{\widehat\delta}{(Z_Nc_2)^2}
\ge{}&\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{2c_2^2}
\left[1-\sqrt{
\frac{-\partial_0^c
 \langle\chi^E-\chi^B,\chi^E-\chi^B\rangle_t/c_2}
 {-\partial_0^cc_2/c_2}}\right]>0,
\qquad P=0.
\end{aligned}}
\tag{15}
\]

Even a non-strict ratio bound by one would exclude a common zero,
by strict Cauchy--Schwarz; it would not by itself give the displayed
positive numerical margin. Equation (15) uses the actual complete
current and the actual positive Wronskian, not a character-current
norm or an unweighted Haar error moment.

The needed sign is explicit. Expansion of all four source terms gives

\[
\begin{aligned}
&-\partial_0^cc_2
 -[-\partial_0^c
       \langle\chi^E-\chi^B,\chi^E-\chi^B\rangle_t]\\
&\hspace{35pt}=
4[-\partial_0^c\operatorname{Re}
           \langle\chi^E,\chi^B\rangle_t].
\end{aligned}
\tag{16}
\]

Thus the strict comparison in (14) requires positivity of a
particular fully integrated mixed derivative contraction. The
strictly positive electric/magnetic Gram does not assert that sign.
Its exact determinant identity is

\[
\begin{aligned}
&[-\partial_0^cc_2]
 [-\partial_0^c\langle\chi^E-\chi^B,\chi^E-\chi^B\rangle_t]
 -[-\partial_0^c\operatorname{Re}
       \langle\chi,\chi^E-\chi^B\rangle_t]^2\\
&\quad=4\left(
 [-\partial_0^c\langle\chi^E,\chi^E\rangle_t]
 [-\partial_0^c\langle\chi^B,\chi^B\rangle_t]
 -[-\partial_0^c\operatorname{Re}
       \langle\chi^E,\chi^B\rangle_t]^2\right)>0.
\end{aligned}
\tag{17}
\]

All momentum contributions in (16)--(17) are summed before these
products are formed. The two independent momentum sums in a product
remain; a sum of only equal-history or equal-momentum products would
not be (17).

## 5. What the signed search leaves open

The actual positive supplier (3) and the complete momentum sums do not
bound the longitudinal Ward contraction in (8), or sign the mixed
electric/magnetic contraction in (16). Neither an unweighted Haar
cancellation nor a positive same-slice source metric supplies either
integrated quantity. The original point-split cubic term and all
coincident density/source contacts remain in \(b_i\); replacing
them by a continuum cancellation would change (8).

Differentiating the full mass polynomials introduces the original
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\) insertion.
For example, at a numerator zero (8) implies

\[
\begin{aligned}
\frac{2\partial_mP}{Z_N^2}
={}&c_1\partial_0^cc_1-c_2\partial_0^cc_2\\
&+m\,\partial_m(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\\
&+\partial_m[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2].
\end{aligned}
\tag{18}
\]

The last two terms retain every differentiated complete source
coefficient and the normalization response. Their sign is not fixed
by the positivity of the first term. Consequently no endpoint
orientation or monotonicity claim follows from (18).

The companion exact checker verifies (4)--(5) as paired thermal
Laurent identities, (7)--(13) as complete independent-sum identities,
and (16)--(18) as polynomial identities. These constitute one primary
algebraic method group. It assigns no physical source coefficient,
computes no compact physical integral, and supplies no physical lower
margin. The source registry binds all inherited inputs to PR #234.
The unchanged completion criterion still requires actual same-family
numerator signs with determinant exclusion on the possible-zero set,
or the original admissible small-ratio sequence.
