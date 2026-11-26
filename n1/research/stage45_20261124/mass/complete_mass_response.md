# The complete mass insertion under the actual normalized blocking

**24 November 2026. Author: GPT-6 Astra Pro, mass/extraction agent.
Human operator: Li Botao. [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This is an exact response theorem and a test of the hypotheses needed
for tuning. It does not assert existence of the physical critical
trajectory. All formulas use the canonical mass in
[the pinned Wilson operator](../../stage30_20261124/wilson/fine/gap_and_locality.md),
not an independently varied hopping normalization.

## 1. Differentiate the complete density before taking a logarithm

Use the actual mass-independent density operators \({\cal T}_j\) of
[exact reference transport](../../stage35_followup_20261124/kernel_normalization/exact_reference_transport.md).
Their gauge reference is the exact correlated marginal \(\pi_j\).
Their full conditional Majorana covariance is
\((I/2-Q_j^\dagger Q_j/6)C^{-1}\). The original scalar mass insertion,
written with its complete spinor and color contraction, is

\[
                  \frac12\sum_x\lambda(x)^TC\lambda(x).
\tag{1}
\]

Every original source remains in the density \(\rho_0(m;\eta)\).
For each nonnegative integer \(n\), finite Grassmann algebra and compact
integration give the exact identity

\[
\begin{split}
 \partial_m^n\rho_J(m;\chi,\eta)
  ={}&(-1)^n{\cal T}_{J-1}\cdots{\cal T}_0
   \left[
     \left(\frac12\sum_x\lambda(x)^TC\lambda(x)\right)^n
                       \rho_0(m;\lambda,\eta)\right].
\end{split}
\tag{2}
\]

The kernels and the reference \(\pi_j\) have no bare-mass dependence.
Consequently no derivative is missing from (2). If an alternative split
puts mass dependence into a Gaussian reference, its derivative and the
opposite density derivative must both be retained; their sum is (2).
Mass-dependent GOOD/BAD labels are not differentiated in this statement:
all those auxiliary labels have first been set to one.

At fixed lattice size the initial exponential is a finite polynomial in
\(m\), so (2) is also valid at zeros of any physical background
Pfaffian. It takes no inverse of the physical Wilson matrix. The same
identity holds after multiplying by any original gauge spectator and
after every original source derivative, including coincident ones.

Let \(V_0\) be the number of original fine sites. In the C10 exterior
norm at fermion radius two, (1) has norm at most \(24V_0\): the full
twelve-coordinate charge form has six unit two-form pairs, each costing
four. Submultiplicativity and the exact C10 contraction yield

\[
 \|\partial_m^n\rho_J\|_{\rm C10}
       \le(24V_0)^n\|\rho_0\|_{\rm C10}.
\tag{3}
\]

The complete source and mark norms can be retained on both sides. This
is an unnormalized density bound. It does not become a physical
susceptibility bound by division by an unspecified scalar coefficient.
For a physical scalar mass, \(m=a m_{\rm phys}\), one derivative costs
the explicit upper bound \(24aV_0\); this is extensive as the cutoff is
removed at fixed physical volume.

## 2. The connected hierarchy wherever the complete logarithm exists

On any of the proved C11 charts the scalar body of \(\rho_j\) is
nonzero. Define the complete action there by
\(S_j=-\log\rho_j\), with the branch already fixed by that theorem.
For a full insertion \(A\), including all its Grassmann degrees, write

\[
 \langle A\rangle_{j\mid j+1}
       =\frac{{\cal T}_j(Ae^{-S_j})}{{\cal T}_j(e^{-S_j})}.
\tag{4}
\]

This quotient is in the complete finite Grassmann algebra. The notation
does not assert that it is a positive probability expectation. Connected
brackets in the following equations mean the ordinary cumulant
polynomials of (4), with the displayed factors in their given order.
All action derivatives are even in the combined Grassmann algebra, so
no permutation sign is hidden when these factors are exchanged.

Differentiating (4) gives

\[
\begin{aligned}
 \partial_mS_{j+1}
     &=\langle\partial_mS_j\rangle_{j\mid j+1},\\
 \partial_m^2S_{j+1}
     &=\langle\partial_m^2S_j\rangle_{j\mid j+1}
       -\langle\partial_mS_j;\partial_mS_j\rangle_{j\mid j+1},\\
 \partial_m^3S_{j+1}
     &=\langle\partial_m^3S_j\rangle_{j\mid j+1}
       -3\langle\partial_m^2S_j;\partial_mS_j\rangle_{j\mid j+1}
       +\langle\partial_mS_j;\partial_mS_j;
                                      \partial_mS_j\rangle_{j\mid j+1}.
\end{aligned}
\tag{5}
\]

For general \(n\), sum over all partitions of the ordered labels
\(1,\ldots,n\). A partition with blocks \(B_1,\ldots,B_k\) contributes

\[
 (-1)^{k-1}
 \left\langle
 \partial_m^{|B_1|}S_j;\ldots;
 \partial_m^{|B_k|}S_j
 \right\rangle_{j\mid j+1}.
\tag{6}
\]

One proof is to expand
\(-\log\langle\exp[-S_j(m+t)+S_j(m)]\rangle_{j\mid j+1}\)
as a formal power series in the commuting increment \(t\), and compare
its complete coefficients. Each label partition supplies exactly one
term in (6). At the original step only the first mass derivative of
the action is nonzero. Equivalently the \(n\)-th derivative of \(S_J\)
is \((-1)^{n-1}\) times the full conditional connected \(n\)-fold
insertion of (1). This includes the scalar coefficient.

The C13 mass coefficient is a fixed linear coefficient test on the
complete source-free retained quadratic. Applying its trace test to
the first line of (5) is its exact bare-mass derivative. This operation
does not replace \(\partial_mS_j\) by its two-fermion part. Every
higher-degree coefficient that contracts to a retained quadratic is
still present.

## 3. An explicit complete quartic contribution to the next mass

The following finite identity checks that last point with all twelve
spin/color coordinates retained. For a complete Gaussian with
covariance \(GC^{-1}\) and odd external mean \(h\), and a real diagonal
site multiplier \(f\), Gaussian completion gives

\[
\begin{split}
 &\left\langle
  \exp\left[-\frac t2\lambda^TCf\lambda\right]
 \right\rangle\\
 &\quad=
 \det(I+tGf)^{1/2}
 \exp\left[-\frac t2h^TCf(I+tGf)^{-1}h\right].
\end{split}
\tag{7}
\]

The square-root branch equals one at \(t=0\). Equation (7) is used as
a finite formal series, so it requires no physical inverse. Differentiating
twice and retaining every scalar, quadratic and quartic term gives

\[
\begin{split}
 \left\langle\left(\frac12\lambda^TCf\lambda\right)^2\right\rangle
 ={}&\frac14(h^TCfh)^2
       -\frac12\operatorname{Tr}(Gf)\,h^TCfh
       +h^TCfGfh\\
    &+\frac14[\operatorname{Tr}(Gf)]^2
       -\frac12\operatorname{Tr}[(Gf)^2].
\end{split}
\tag{8}
\]

For a single fine site in the actual C10 conditional Gaussian, all
diagonal covariance entries in its full spin/color block equal
\(121/243\) times \(C^{-1}\), and its mean, in the transported frame,
is \(h=\chi/(9\sqrt3)\). The charge form is unchanged by that color
transport. Thus the exact result at that site is

\[
 \frac{(\chi^TC\chi)^2}{4\cdot59049}
 -\frac{605}{59049}\chi^TC\chi
 +\frac{439230}{59049}.
\tag{9}
\]

There are eighty-one fine sites in a cell. If the input action has
the local interaction
\(v\sum_x[\lambda(x)^TC\lambda(x)/2]^2\), differentiation of its
complete output action with respect to \(v\) at \(v=0\), relative to
this C10 reference, gives per coarse cell

\[
 \frac{v}{729}\left(\frac12\chi^TC\chi\right)^2
 -\frac{1210v}{729}\left(\frac12\chi^TC\chi\right)
 +\frac{146410v}{243}
\quad\text{at first order in }v.
\tag{10}
\]

Equation (10) means the exact coefficient of the first derivative at
zero; it makes no assertion that higher powers of \(v\) vanish. Those
powers remain in the original full exponential and its exact output.
The nonzero middle term is an explicit quartic-to-mass response.
This is the actual contact-reference contraction, not a claimed
Wilson physical susceptibility or a replacement of its Gaussian.

## 4. Physical Ward differentiation keeps the three-fermion defect

The original finite-source Ward identity is equation (21) of
[current_and_ward.md](../../stage30_20261124/wilson/ward/current_and_ward.md).
It contains the complete defect \(B(x)\) in that file's equation (19),
including its three-fermion hopping variation. In the canonical Wilson
field convention the current and the odd derivation are independent of
\(m\), and the only explicit mass derivative of that defect is

\[
                  \partial_m B(x)=\gamma(F^a(x))\lambda^a(x).
\tag{11}
\]

For any mass-independent original insertion \(O\), the strictly positive
thermal partition gives the exact normalized response

\[
 \partial_m\langle O\rangle_m
  =-\left\langle O;
           \frac12\sum_y\lambda(y)^TC\lambda(y)\right\rangle_m.
\tag{12}
\]

For a mass-dependent insertion, add its expected explicit derivative.
Apply this rule to every term of that Ward identity, including
\(Q_\xi O\). The result retains (11), the connected insertion (12) in
the current and in the entire defect, and all differentiated original
source contacts. In particular the three-fermion defect combined with
the quadratic mass insertion is a five-fermion insertion before any
spectator is contracted. An odd spectator produces the corresponding
complete even coefficient; there is no reason to delete it. Equation
(2) transports the resulting identity through every exact block.

Neither positivity of the thermal partition nor positivity of a
lifted fine Pfaffian assigns a sign to these mixed connected responses.
A separate quantitative transversality estimate is required.

## 5. Real-mass interaction bounds do not give that transversality

Here is a counterexample to an inference about the admitted-input
class, not a counterexample to the original Wilson mass family. Fix
a nonzero real-mass interval containing zero and choose a positive number \(s\)
small enough that the complete onsite quadratic with coefficient
\(s\) satisfies both of the C12 GOOD and full compact interaction caps.
Such an \(s\) exists: its rooted canonical norm is at most
\(6h_{\rm fine}^2e^{1024a}s\), with the input weights of the component
theorem. It has no gauge-variable dependence and retains every site,
spinor and color coordinate.

In the input log density insert the complete local interaction

\[
 s\sin(2m/s)\,
                 \frac12\sum_x\lambda(x)^TC\lambda(x).
\tag{13}
\]

On every real \(m\), its norm is bounded by the same cap, independently
of its mass derivative. The physical quadratic in this family is
exactly the Wilson quadratic at mass

\[
              m-s\sin(2m/s).
\tag{14}
\]

Restrict the displayed interval so that \(|m|+s\) stays in the signed
gap interval. The full fine/source bounds remain available for every
member of this family. Nevertheless the derivative of (14) at zero
equals minus one. Any differentiable output condition of the ordinary
Wilson family is composed with (14), so its mass derivative at zero
changes sign. In particular, the positive derivative proved for the
first-step condition in PR 53 is not a universal consequence of the
two real-mass interaction caps.

On a complex mass disk of fixed radius \(R>0\), (13) instead has
size at least \(s\sinh(2R/s)\) at \(m=iR\). Thus a uniform complete
complex-mass norm, or an independently propagated derivative norm,
rules out this example. The existing real-mass C12 input hypotheses
alone do not. The actual Wilson family begins with no interaction
(13); the unresolved work is to bound the derivative of its actual
generated complete interaction, using (2)--(6).

## 6. Consequence for B08

Equations (2), (5), (8) and (12) identify the full object that must be
estimated. They preserve all sixty-eight C13 coefficient tests and the
entire remainder. They do not supply a uniform lower bound for the
physical Ward response, a cutoff-uniform signed physical denominator,
or membership of the tuned sequence in the next input class.
Those are the remaining interacting assertions; B08 stays open.
