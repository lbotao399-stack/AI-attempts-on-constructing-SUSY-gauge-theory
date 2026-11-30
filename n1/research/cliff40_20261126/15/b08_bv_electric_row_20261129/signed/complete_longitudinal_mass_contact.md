# The complete mass contact in the longitudinal Ward row

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance.
Input: PR #236, commit f029481e684c69c9d0a0d69da4dccae9fedb08a9,
tree b67e0620e3d8ee4b0f5e31a34314987b7a4732df.

**Scope: diagnostic replay, zero new primary scientific groups.**
The first mass-contact identity was already recorded in
[the PR233 acceptance review, section 5](inputs/prior_marked_signal_acceptance.md).
This note spells out its graded derivation, its complete higher-contact
version, and its cancellation in the original longitudinal derivative.
It keeps the direct electric-row target on the possible numerator-zero
set. It establishes no actual numerator endpoint, determinant margin,
admissible small-ratio sequence, or new completion credit. The reviewed
score remains 1011/25 = 40.44.

## 1. Original physical family and the direct electric row

Retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad g_N^2=1/\log N,\qquad \beta_N=4\log N,
\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The original readouts, Pfaffian polynomials and normalization are those
of [the original condition](inputs/original_condition.md). In particular,
\(\widehat c_i=Z_Nc_i\), and likewise for the other readouts. The
complete \(B_0\) is the mass-independent polynomial in equation (19) of
[the full current identity](inputs/current_and_ward.md), after subtracting
\(m\chi\). It contains every product, Bianchi, force, Wilson, and
point-split cubic contribution. Its expectation is mass-dependent.

Use the existing positive Wronskian
\(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0\), where
\(\partial_0^cf(t)=[f(t+1)-f(t-1)]/2\). This scalar Wronskian is distinct
from the Wilson operator appearing inside \(B_0\). The inherited
[same-mass identity](inputs/complete_momentum_signed_ward_relation.md),
equation (8), is

\[
\boxed{\begin{aligned}
\frac{2P}{Z_N^2}
 &=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\\
2\delta&=W+c_1b_2-c_2b_1.
\end{aligned}}
\tag{2}
\]

Here all factors have the same mass and running coupling. Each product
is a product of two independent physical histories. In the complete
momentum representation each factor sums over its own common momentum;
the two labels \(p_1,p_2\) remain independent. Both thermal images and
every state remain, including the equal-transfer-eigenvalue terms in
the actual current norm.

The previously defined electric/magnetic derivative Gram entries are
\(A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t\),
\(C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\),
and \(G_+=-\partial_0^cc_2(t)>0\), with the complete physical pairing
of [the derivative theorem](inputs/original_electric_magnetic_derivative_gram.md).
Thus \(\tau_1=-(A+C)\). The original
[common-zero identity](inputs/original_ward_common_zero_geometry.md) gives

\[
\boxed{
P=0\quad\Longrightarrow\quad
\frac{\delta}{W}=
\frac{A+C}{G_+}=
\frac{(A+C)/c_2(t)}{G_+/c_2(t)}.}
\tag{3}
\]

The desired positive separation concerns \(A+C\) on this feasible
set. It does not require the stronger assertion \(C>0\). The actual
denominator remains

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}
                 T^{(N-t-2)/2}\right\|_2^2>0.
\tag{4}
\]

Neither (2) nor (3) evaluates the sign of \(A+C\), or an endpoint of
\(P\). They identify the original quantities that must be controlled.

## 2. The original scalar insertion has a nonzero Ward contact

The original uniform scalar source is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\).
It is even and includes every lattice site. The original odd variation
is \(Q_\xi\lambda=-g_N^{-1}\gamma(F)\xi\), with the complete clover.
Using \(\gamma(F)^TC=-C\gamma(F)\) and the full graded rule gives

\[
\begin{aligned}
Q_\xi\Sigma
 &=\sum_x(Q_\xi\lambda_x)^TC\lambda_x
 =\frac1{g_N}\sum_x\xi_x^TC\chi_x,\\
Q_\xi(\Sigma^r)
 &=\frac r{g_N}\Sigma^{r-1}\sum_x\xi_x^TC\chi_x
 \qquad(r\ge1).
\end{aligned}
\tag{5}
\]

Here \(r\) is the number of full scalar insertions. This is a finite
Grassmann-polynomial identity; repetitions at the same site and all
their nilpotent cancellations are included. There is no inverse of
a background fermion matrix.

Take the original parameter supported on the sink slice and the original
probe \(O=\chi(0)\). Its support is disjoint from the variation, so
\(Q_\xi O=0\). The ordered insertion is \(\Sigma^rO\). Since
\(\Sigma\) is even, \(Q_\xi(\Sigma^rO)=(Q_\xi\Sigma^r)O\).
The full Ward identity therefore yields, before normalization,

\[
\boxed{
\widehat s_i^{\Sigma^r}+\widehat b_i^{\Sigma^r}
       +m\widehat c_i^{\Sigma^r}
 =r\widehat c_i^{\Sigma^{r-1}},\qquad r\ge1.}
\tag{6}
\]

A superscript \(\Sigma^r\) means the same complete original readout
with \(r\) scalar insertions, without a connected subtraction. In
particular it includes every contact when a scalar source meets either
original current. The case \(r=0\) is the original homogeneous Ward
identity. The \(r=1\) contact is \(\widehat c_i\), even though the
original two current supports are separated. The separation does not
separate the uniform scalar insertion from the sink.

For the linear part of \(B_0\), these readouts contain \(2r+2\)
gluinos; the cubic part contains \(2r+4\). Their coefficients are the
full complementary Pfaffian polynomials, including all singular charts.
No disconnected scalar part or point-split cubic contact is dropped.

## 3. Cancellation of the explicit Wronskian in the mass derivative

For any original mass-independent source,
\(\partial_m\widehat\Phi=-\widehat\Phi^\Sigma\).
The uniform insertion also commutes with the centered difference.
Differentiate the unnormalized form of the first equation in (2):

\[
\begin{aligned}
2\partial_mP={}&
 \widehat c_1\partial_0^c\widehat c_1
 -\widehat c_2\partial_0^c\widehat c_2\\
&-m\big[
 \widehat c_1^\Sigma\partial_0^c\widehat c_1
 +\widehat c_1\partial_0^c\widehat c_1^\Sigma
 -\widehat c_2^\Sigma\partial_0^c\widehat c_2
 -\widehat c_2\partial_0^c\widehat c_2^\Sigma\big]\\
&-(\partial_0^c\widehat c_1^\Sigma)\widehat b_1
 -(\partial_0^c\widehat c_1)\widehat b_1^\Sigma
 +(\partial_0^c\widehat c_2^\Sigma)\widehat b_2
 +(\partial_0^c\widehat c_2)\widehat b_2^\Sigma.
\end{aligned}
\tag{7}
\]

Substitute the complete identities
\(\widehat b_i=-\widehat s_i-m\widehat c_i\) and
\(\widehat b_i^\Sigma=\widehat c_i-\widehat s_i^\Sigma
-m\widehat c_i^\Sigma\). All four explicit mass terms cancel.
The contact \(\widehat c_i\) cancels the entire first line of (7).
Using \(s_1=\partial_0^cc_2-2\tau_1\) and
\(s_2=\partial_0^cc_1-2\tau_2\) then gives exactly

\[
\boxed{\begin{aligned}
\partial_mP=-\big[
 &(\partial_0^c\widehat c_1^\Sigma)\widehat\tau_1
 +(\partial_0^c\widehat c_1)\widehat\tau_1^\Sigma\\
 &-(\partial_0^c\widehat c_2^\Sigma)\widehat\tau_2
 -(\partial_0^c\widehat c_2)\widehat\tau_2^\Sigma\big].
\end{aligned}}
\tag{8}
\]

There is no remaining positive Wronskian term that can establish the
orientation of a numerator crossing. Each of the four terms in (8)
places the full scalar insertion in one of the two independent
histories. Its other history is unaltered. This is not a joint-source
replacement for a product of physical amplitudes.

The finite all-order identity is, for every integer \(r\ge0\),

\[
\partial_m^rP=(-1)^r\sum_{k=0}^r\binom rk
\big[(\partial_0^c\widehat c_1^{\Sigma^k})
       \widehat\tau_1^{\Sigma^{r-k}}
 -(\partial_0^c\widehat c_2^{\Sigma^k})
       \widehat\tau_2^{\Sigma^{r-k}}\big].
\tag{9}
\]

The integer \(k\) counts the insertions assigned to the first history.
Both histories retain their own full Pfaffians and all contacts.
The exact inherited degree \(12N^4-2t\) of \(P\) makes (9) zero
above that degree, by the complete polynomial identity, not by
discarding individual source terms.

At \(P=0\), division by the same physical \(Z_N^2c_2(t)^2\)
in (8) expresses the current-normalized slope in terms of four actual
mixed scalar-inserted amplitudes. Differentiating \(P/Z_N^2\) adds
\(2\langle\Sigma\rangle P/Z_N^2\), which is exactly zero there.
It does not remove any of the four mass-inserted amplitudes.

## 4. What the inherited mass bounds and coefficients supply

[The complete thermal response theorem](inputs/thermal_response.md)
already proves, on all \(6N^3\) canonical one-particle modes,

\[
0\le\partial_mF_m^{\rm can}
 \le\frac{6N^3}{1+m}F_m^{\rm can},\qquad
0\le\partial_mT_m\le\frac{6N^3}{1+m}T_m
\tag{10}
\]

in its kinetic-centered convention. The first result uses every hole
occupation in \(\det B_m\,\Gamma(B_m^{-1})\), with the original
mass-independent pairing matrices on both sides. It also gives
\(\|\partial_m(T_m^N/Z_N)\|_1\le3N^4/(1+m)\).
These are inherited results, not new verification credit here.

Equation (10) does not order arbitrary powers with intervening complete
current marks. The current and density derivatives in both thermal
arcs remain. In particular it gives no sign for the four mixed
correlations in (8), and no current-relative estimate of their sum.
The complete mass contact (6) is required when using (10) in the Ward
identity; dropping it would manufacture a positive slope term.

[The original numerator calibration](inputs/full_ward_numerator_calibration.md)
already proves its exact degree, a positive highest mass coefficient,
and a positive highest coefficient of
\((\partial_mP)\widehat\delta-P\partial_m\widehat\delta\).
It already proves the nonzero highest coefficients of both original
electric responses. Those are coefficient statements, not values or
derivative signs on the cap. They are not new nonidentity results in
this continuation.

## 5. Endpoint and admissible-sequence search outcome

The actual longitudinal contraction remains
\((\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\).
Its comparison with \(W/2592\) at either cap endpoint has not been
established. Consequently no actual same-mass signs
\(P(-1/2592)<0<P(1/2592)\) are asserted. Other original admissible
mass brackets remain permitted; these cap endpoints are not an added
acceptance requirement.

On \(P=0\), the direct target remains the actual positive ratio in
(3), together with a certified margin if a quantitative determinant
margin is claimed. Neither strictness of the full derivative Gram nor
the source-free mass order evaluates its electric row \(A+C\).

On the original regular set, the unchanged alternative is

\[
\frac{P}{\widehat\delta}
 =\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
        {W+c_1b_2-c_2b_1},
\qquad N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0
\tag{11}
\]

along an original admissible mass sequence. No such sequence is
constructed. Possible common zeros retain the inherited vanishing-order
criterion. No extra uniqueness, uniform slope, fixed bracket, or
particular comparison theorem is made a prerequisite.

## 6. Diagnostic verification and source binding

The companion [read-only verifier](verify_complete_longitudinal_mass_contact.py)
checks the original charge/Clifford identity on all three colors and
all four spinor positions, the complete twelve-generator scalar powers
through saturation, and exact symbolic cancellation in (7)--(9).
It checks (3) under the exact original numerator-zero identity.
The finite exterior calculation checks the local source-contact
algebra; it is not a replacement Wilson regulator or a physical
integral evaluation. All eight complete input files are bound to
PR236 by [source_provenance.json](source_provenance.json).

One diagnostic method group is replayed, with zero additional primary
scientific groups. Its [receipt](complete_longitudinal_mass_contact_receipt.json)
claims no physical signed value or completion credit. The previous
packets, original sources, ledger, acceptance criteria, and direct Ward
branch remain unchanged.
