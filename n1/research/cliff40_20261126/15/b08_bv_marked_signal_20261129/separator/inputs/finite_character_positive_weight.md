# A disjoint-staple contraction of the character remainder

Author: ChatGPT, GPT-6 Astra Pro, internal agent `/root/contracted_tail_40`.
Frozen input: PR #229, `de25a119e610177b1b97456b57e6f7380c62cc61`,
tree `0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef`.

The calculation below gives a full-lattice error bound at the original
coupling. It does not evaluate the original current center or its Haar
second moment. In particular, its exponentially small gauge factor is an
upper bound, not a lower margin for the physical current.

## 1. Fixed original quantities

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad \beta_N=4\log N.
\tag{1}
\]

The original gauge weight is the product of all \(6N^4\) plaquette
kernels \(e^{-\beta_N(1-x_p)}\), where \(x_p=\operatorname{tr}_2U_p/2\).
Write this weight as \(w\), and write \(w_J\) for the product of their
original finite character sums through representation label \(J\).
Every norm and bracket in Sections 2--5 uses normalized product Haar
measure, without a fermion determinant in that measure. The complete
Pfaffian and source insertions remain inside their original hatted
source polynomials.

Let \(q\) be the positive omitted one-plaquette character coefficient
mass. The pinned character proof gives

\[
|k_J(x)|\le1-q,\qquad
|e^{-\beta_N(1-x)}-k_J(x)|\le q,
\tag{2}
\]

and, at the prescribed cutoff,

\[
J=\lceil64\log N\rceil-2,\qquad 0<q<N^{-128}.
\tag{3}
\]

No replacement of \(\beta_N\) by a generic coupling is made. The
selected temporal edges are exactly those of the pinned staple proof,
with spatial coordinate sum zero modulo three. Their number is
\(S=N^4/3\). No plaquette meets two selected edges; \(6S=2N^4\)
plaquettes meet one, and \(4N^4\) meet none.

For a selected edge and fixed remaining links, each of its six
plaquette traces is a unit real linear functional of its unit
quaternion. For \(k\) such original factors define their uniform
conditional norm bound by

\[
a_k=\left[e^{-2k\beta_N}
 \frac{2I_1(2k\beta_N)}{2k\beta_N}\right]^{1/2}.
\tag{4}
\]

This is a bound for a combined incident product, not a product of
separate plaquette norms. Indeed its exact squared conditional integral
is \(e^{-2k\beta_N}2I_1(2|v|)/(2|v|)\), with \(|v|\le k\beta_N\).
The nonnegative radial power series in the pinned staple proof makes
this expression at most \(a_k^2\), including a zero staple.

If any of those \(k\) factors is replaced by its finite character sum,
the resulting product differs from the all-original product in uniform
norm by at most \(kq\). Therefore every such mixed product has
conditional Haar norm at most

\[
a_k+kq.
\tag{5}
\]

The factors are combined before this absolute bound is taken.

## 2. Plaquette telescoping and a grouped bound

Telescoping the full product over its \(6N^4\) original plaquettes,
each error summand contains one plaquette remainder. If that plaquette
meets a selected edge, (2) leaves five mixed factors on that edge and
six on every other selected edge. If it meets none, all selected
edges have six. Conditional integration over the disjoint batch gives
the valid bound

\[
\boxed{
\|w-w_J\|_2\le
2N^4q(a_5+5q)(a_6+6q)^{S-1}
+4N^4q(a_6+6q)^S.}
\tag{6}
\]

There is no independence assumption about the remaining links. All
conditional estimates are uniform in them, and their normalized Haar
integral has mass one.

The following grouped version also retains the finite coefficient mass
on every plaquette meeting no selected edge. First telescope only the
six factors in one selected star. The conditional norm of its complete
error is at most

\[
6q(a_5+5q).
\tag{7}
\]

Consequently its complete finite product has conditional norm at most
\(a_6+6q(a_5+5q)\). The remaining \(4N^4\) factors have finite-product
modulus at most \((1-q)^{4N^4}\), and exact-minus-finite modulus at most
\(1-(1-q)^{4N^4}\). Split the full product error into the remaining-factor
error times all exact stars, plus the finite remaining product times
the star-product error. Integrate the selected stars conditionally and
telescope their products. This proves

\[
\boxed{\begin{aligned}
\|w-w_J\|_2\le{}&
\big[1-(1-q)^{4N^4}\big]a_6^S\\
&+(1-q)^{4N^4}
\left[\big(a_6+6q(a_5+5q)\big)^S-a_6^S\right].
\end{aligned}}
\tag{8}
\]

The difference of powers is the positive finite sum

\[
6q(a_5+5q)\sum_{j=0}^{S-1}
\big(a_6+6q(a_5+5q)\big)^j a_6^{S-1-j}.
\tag{9}
\]

Equation (9), rather than subtraction of rounded nearly equal powers,
is the appropriate evaluation rule for (8). The same argument proves

\[
\|w\|_2\le a_6^S,\qquad
\|w_J\|_2\le(1-q)^{4N^4}
\big(a_6+6q(a_5+5q)\big)^S.
\tag{10}
\]

These upper bounds retain the common extensive gauge suppression that
is absent from a uniform scalar character-tail estimate.

## 3. The bound along the prescribed trajectory

The two radial norms in (8) have the exact comparison

\[
\frac{a_5}{a_6}\le(6/5)^{3/4}<6/5.
\tag{11}
\]

For completeness, the Haar marginal of its scalar kernel is

\[
e^{-r}\frac{2I_1(r)}r
=\frac2\pi\int_0^2e^{-ru}\sqrt{u(2-u)}\,du.
\tag{12}
\]

After multiplying by \(r^{3/2}\) and substituting \(z=ru\), the
right side becomes

\[
\frac2\pi\int_0^{2r}e^{-z}\sqrt z\sqrt{2-z/r}\,dz.
\tag{13}
\]

It increases with positive \(r\): the domain increases and the
nonnegative integrand increases at every common interior point.
Apply this with \(r=10\beta_N,12\beta_N\) and take square roots to
obtain (11). The entire positive series also gives

\[
a_6\ge e^{-6\beta_N}=N^{-24},\qquad
q/a_6<N^{-104}.
\tag{14}
\]

At every original admissible \(N\),

\[
\frac{6q(a_5+5q)}{a_6}
<6q\left(\frac65+5N^{-104}\right)<9q,
\tag{15}
\]

where the last inequality already follows from
\(N^{-104}\le36^{-2}=1/1296\) and
\(6(6/5+5/1296)=7801/1080<9\).
Also \((1-q)^{4N^4}\ge1-4N^4q>1/2\).

Divide the right side of (8) by the right side of the second bound in
(10). Bernoulli's inequality and
\(1-(1+x)^{-S}\le Sx\) for \(x\ge0\) give

\[
\begin{aligned}
&\frac{\text{right side of (8)}}
 {(1-q)^{4N^4}\big(a_6+6q(a_5+5q)\big)^S}\\
&\quad\le
\frac{1-(1-q)^{4N^4}}{(1-q)^{4N^4}}
+1-\left(\frac{a_6}{a_6+6q(a_5+5q)}\right)^S\\
&\quad<8N^4q+9Sq
=11N^4q
<N^{-123}.
\end{aligned}
\tag{16}
\]

The denominator of (16) is an explicit **upper scale**, not the actual
norm of \(w_J\), not the current center, and not a physical partition
function. Equation (16) proves a uniform small error on that scale.
It does not prove the lower margin required by the original task.

There is also an exact relative-weight bound at this same cutoff.
Every original plaquette factor obeys
\(e^{-\beta_N(1-x_p)}\ge e^{-2\beta_N}=N^{-8}\). Hence (2)--(3) give

\[
\left|\frac{k_J(x_p)}{e^{-\beta_N(1-x_p)}}-1\right|
\le N^8q<N^{-120}<1.
\tag{16a}
\]

In particular \(k_J(x_p)>0\) throughout the complete gauge domain at
the prescribed cutoff. Multiplying the interval in (16a) over all
original plaquettes proves

\[
|w-w_J|\le\big[(1+N^8q)^{6N^4}-1\big]w
<12N^{-116}w.
\tag{16b}
\]

For the last strict inequality use the nonnegative binomial series:
\((1+x)^M-1\le Mx/(1-Mx)\) when \(0\le Mx<1\), with
\(M=6N^4\) and \(x=N^8q\). Here \(Mx<6N^{-116}<1/2\).
For the two-history product the same proof replaces \(6N^4\) by
\(12N^4\), giving the strict bound \(24N^{-116}w(U_1)w(U_2)\).
This is relative control of the positive gauge weight. The complete
source and Pfaffian need not have a pointwise sign, so it supplies no
relative control of a signed current integral by itself.

## 4. The actual current and two independent histories

Keep the complete original source polynomial \(\widehat c_2(U,m)\)
and its actual unweighted Haar second moment. The finite center obeys

\[
\left|Z_Nc_2-\int w_J(U)\widehat c_2(U,m)\,dU\right|
\le\|w-w_J\|_2
\left\langle|\widehat c_2(U,m)|^2\right\rangle_{
\mathrm{Haar}}^{1/2}.
\tag{17}
\]

The quantity \(\|w-w_J\|_2\) in (17) may be replaced by the explicit
right side of (8). No coefficient budget is substituted for the actual
second moment. Equation (17) yields a current lower margin only after
an actual signed finite center is computed and exceeds its entire
right side. Neither that center nor that comparison is supplied here.

For the two original independent histories, exact tensor-product
factorization of the Haar norm gives

\[
\begin{aligned}
&\|w(U_1)w(U_2)-w_J(U_1)w_J(U_2)\|_2\\
&\quad\le(\|w\|_2+\|w_J\|_2)\|w-w_J\|_2\\
&\quad\le\left[a_6^S+(1-q)^{4N^4}
\big(a_6+6q(a_5+5q)\big)^S\right]
\|w-w_J\|_2,
\end{aligned}
\tag{18}
\]

followed by (8). It is not permissible to set \(U_1=U_2\).

The inherited real numerator and determinant kernels are

\[
\begin{aligned}
P(U_1,U_2)&=\widehat s_2(U_1)\widehat\tau_1(U_2)
-\widehat s_1(U_1)\widehat\tau_2(U_2),\\
\widehat\delta(U_1,U_2)&=\widehat c_1(U_1)\widehat\tau_2(U_2)
-\widehat c_2(U_1)\widehat\tau_1(U_2).
\end{aligned}
\tag{19}
\]

As in the pinned orientation proof, both kernels can be paired by
averaging their two orders of histories before their squared norm is
taken. The symmetric gauge remainder in (18) preserves that exact
integral. Thus the outer matrix of the two normalized integration
errors is bounded by

\[
\frac{\|w\otimes w-w_J\otimes w_J\|_2^2}
 {(Z_Nc_2)^4}\,
\mathcal K^{\mathrm{Haar,paired}}.
\tag{20}
\]

The errors themselves are divided by the original \((Z_Nc_2)^2\).
Every one of the thirteen complete unweighted Haar bilinears from
PR #229, including its signed off-diagonal contributions, enters the
inherited formula for this matrix. Its exact unweighted paired
off-diagonal cancellation gives no physical sign for (19).

## 5. Exact source-dependent remainder before any scalar bound

There is also an exact interface which keeps each source in the
remainder integration. Hold all unselected links fixed. Write
\(w_{\mathrm{rest}}\) and \(w_{\mathrm{rest},J}\) for the respective
products on the \(4N^4\) plaquettes containing no selected edge;
write \(W_{e,J}\) for the complete six-factor finite kernel at selected
edge \(e\). Its exact counterpart is
\(e^{-6\beta_N}e^{v_e\cdot q_e}\). These are factors of the same original
weight, without any conditional normalization.

Let \(z_e\) be a formal staple argument, independent of all source
coefficients, until evaluation. In the following display a polynomial
in the selected link coordinates acts by replacing those coordinates
with derivatives in \(z_e\). Define the entire function in that
display by its series, including its value at zero:

\[
F(z_e)=\sum_{r=0}^{\infty}
\frac{|z_e|^{2r}}{4^r r!(r+1)!}.
\tag{21}
\]

Then the exact conditional source-weighted squared error is

\[
\begin{aligned}
&\int\prod_{e\,\mathrm{selected}}dU_e\,
|\widehat c_2(U,m)|^2(w-w_J)^2\\
={}&w_{\mathrm{rest}}^2 e^{-12\beta_NS}
\left[
|\widehat c_2|^2(\{\partial_{z_e}\})
\prod_eF(z_e)
\right]_{z_e=2v_e}\\
&-2w_{\mathrm{rest}}w_{\mathrm{rest},J}e^{-6\beta_NS}
\left[
\left(|\widehat c_2|^2\prod_eW_{e,J}\right)
(\{\partial_{z_e}\})\prod_eF(z_e)
\right]_{z_e=v_e}\\
&+w_{\mathrm{rest},J}^2
\left[
\left(|\widehat c_2|^2\prod_eW_{e,J}^2\right)
(\{\partial_{z_e}\})\prod_eF(z_e)
\right]_{z_e=0}.
\end{aligned}
\tag{22}
\]

All coefficients, including their complete complementary Pfaffians,
are held fixed during these formal derivatives. Differentiation is in
\(z_e\) and evaluation is afterward; differentiating in \(v_e\) after
inserting \(2v_e\) would insert spurious factors of two. Equation (22)
follows by expanding the square into its three terms and applying the
pinned entire Haar tensor to each **complete** polynomial. It is valid
on every retained-kernel chart. It requires no inverse and no pointwise
positivity of a source polynomial.

Normalized Haar measure and Cauchy--Schwarz give the additional valid
bound

\[
\left|\int(w-w_J)\widehat c_2\,dU\right|^2
\le\int(w-w_J)^2|\widehat c_2|^2\,dU.
\tag{23}
\]

The remaining integral of (22) is precisely the right side of (23).
It is not generally ordered relative to the square of the right side
of (17). Either rigorous bound can be used once evaluated. In (22)
the signed middle term must be contracted before an absolute bound.
At (3), its scalar contraction before the factor \(-2\) is
nonnegative by (16a); the subtraction is retained. The analogous
off-diagonal source contractions have no such sign conclusion.

The relative-weight bound (16b) supplies the further rigorous estimate

\[
\left|\int(w-w_J)\widehat c_2\,dU\right|^2
\le\big[(1+N^8q)^{6N^4}-1\big]^2
\int w^2|\widehat c_2|^2\,dU.
\tag{23a}
\]

The last integral is the complete source second moment with the actual
gauge weight squared. It is not the square of the signed center and
has not been evaluated here. Its corresponding two-history matrix
uses the factor with \(12N^4\) and the complete source Gram weighted
by \(w(U_1)^2w(U_2)^2\), still divided by \((Z_Nc_2)^4\).

For the two-history pair, the analogous full source-weighted error
matrix is an exact sum of three tensor-product contractions: use,
respectively, the single-history weights \(w^2\), \(ww_J\), and
\(w_J^2\), with coefficients \(1,-2,1\). Each of these weights is
inserted into the original full bilinear formula. At (3) all three
weights are positive by (16a); their off-diagonal source pairings
remain signed and the middle tensor-product contribution is
subtracted. For unpaired kernels (19), this is
\(3\times13=39\) specified single-history bilinear family evaluations
before any reuse between weights. For paired kernels, twenty-one
real single-history pairings per weight suffice, hence
\(3\times21=63\) specified families. These are family counts, not
operation counts or an assertion of a speedup. The eight unweighted
source-support identities from PR #229 cannot be assumed for these
weighted families. In particular their paired off-diagonal entry
must be calculated, not set to zero.

The pure-gauge factor itself has the exact three-contraction expression

\[
\|w\otimes w-w_J\otimes w_J\|_2^2
=\left(\int w^2\right)^2
+\left(\int w_J^2\right)^2
-2\left(\int ww_J\right)^2.
\tag{24}
\]

Equations (22)--(24) organize computations; the remaining physical
gauge contractions have not been executed in this packet.

## 6. Compatible six-staple local check

A selected temporal link has six distinct neighboring temporal links.
Set its surrounding spatial links to the identity. Varying those six
neighboring links independently realizes arbitrary six unit staple
coefficient vectors, with inversion when required by the plaquette
orientation. The following six rational vectors therefore form
compatible local data on an original star:

\[
(1,0,0,0),\ (0,1,0,0),\ (0,0,1,0),\ (0,0,0,1),\
(-1,0,0,0),\ (1,2,2,4)/5.
\tag{25}
\]

This conditional local assignment is only a check of the integration
method. It is not an evaluation of the complete physical source.
For this check only, take finite character label \(J=1\) and expand
in the local coupling \(\beta\). Write \(x_i\) for the six scalar
plaquette traces on that star. The finite scalar kernel is

\[
k_1(x)=e^{-\beta}
\left[\frac{2I_1(\beta)}\beta
+\frac{8I_2(\beta)}\beta x\right].
\tag{26}
\]

The exact coefficient of \(\beta^2\) in the six-factor remainder is

\[
[\beta^2](W-W_1)=\frac18\sum_{i=1}^6(4x_i^2-1).
\tag{27}
\]

Its first nonzero squared Haar coefficient has two independent
calculations. Direct quaternion moments and spin-one character
orthogonality both give

\[
\begin{aligned}
[\beta^4]\int(W-W_1)^2\,dU
&=\frac1{192}\left[
4\sum_{i,j=1}^6(v_i\cdot v_j)^2-36\right]\\
&=\frac1{192}\left(4\frac{252}{25}-36\right)
=\frac9{400}.
\end{aligned}
\tag{28}
\]

Here \(v_i\) refers only to the six unit coefficient vectors in (25),
not the \(\beta\)-weighted staple argument of (22). The verifier also
checks the full signed three-term expansion against direct squaring
through order six, with a nonconstant polynomial source multiplier.
Those coefficients are recorded exactly in its receipt. They do not
supply a physical endpoint or the \(N\)-dependent current margin.
The all-\(N\) result of this packet is (8), (16), and their full-source
applications, not this finite coefficient check.

## 7. Contacts, conditioning, and acceptance

The gauge weights have no mass dependence. A mass derivative therefore
acts on the complete original source polynomial, with the full mass
insertion and every explicit source derivative. It leaves the original
two-, four-, and six-fermion coefficient families inside (17), (20),
and (22). No retained Pfaffian is divided out. The original cubic
breaking term and its coupling coefficient remain unchanged.

An original link derivative acts on the complete polynomial, all
staple arguments and the remaining gauge factors. The finite character
force boundary from the pinned character proof must also be retained.
The zeroth-order remainder bounds in this packet do not by themselves
bound these additional derivative-source norms. Their complete
polynomials and tensors must be included when a derivative estimate is
used. The original normalized numerator derivative also contains
\(-2P\,\partial_m(Z_Nc_2)/(Z_Nc_2)^3\), with the corresponding
determinant contact. Neither contact is removed by (22).

All exact contractions retain signed coefficients until the stated
Cauchy or triangle inequality. Cancellation in the three terms of
(22) can demand high precision; (9) avoids one unnecessary subtraction
but does not establish conditioning of the complete source network.
The remaining contracted factors couple many links, so no bound on
total contraction cost or certified speedup relative to direct Ward
has been proved.

The following remain open: an actual signed original character
current center; its actual unweighted Haar second moment or an adequate
source-weighted remainder; a strict current margin; and same-mass
signed numerator endpoints with a determinant exclusion, or an
admissible sequence satisfying

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0.
\tag{29}
\]

No score increment is claimed. The ledger, original criterion, and
direct-Ward branch are unchanged.
