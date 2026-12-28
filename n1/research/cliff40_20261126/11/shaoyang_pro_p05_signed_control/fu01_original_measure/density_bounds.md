# An actual one-link density bound and a signed-loss bound on the known negative patch

Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro,
agent /root/fu01_density. Input #256:
84406798eefa2d598621201d330361614a3e9d10. The original source and
transfer lemmas are inherited from that packet and its pinned main inputs.
The same-law requirements of #246 and #260 are retained. No original
finite-box sign or source replay is repeated here.

## 1. Original physical law and a specified positive reference

Let V=N^4, N>=3, m=-t, 0<=t<=1/2592. Retain the original compact SU(2)
Wilson gauge weight exp(-beta S(U)), periodic spatial and antiperiodic
Majorana temporal boundary, charge orientation Pf(CD)/Pf(C), and every
original canonical coefficient p_I(-t,U). The results hold for every beta>=0;
the explicit witness evaluation below uses beta=4 log N.

Put
$$
s=t+c/V,\qquad c\ge12/7,\qquad
p_s(U)=\operatorname{Pf}(CD_W(s))/\operatorname{Pf}(C)>0,\qquad
d\mu_s=Z_s^{-1}e^{-\beta S}p_s\,dH.
$$
The physical mass remains -t. This is an explicitly compensated change of
positive reference on the same gauge law, as in #260 Section 3.1.

Define the unchanged full canonical source envelope and its reference ratios
$$
\mathcal M(U)=\max_{I\ {\rm even}}2^{-|I|}|p_I(-t,U)|,\qquad
P=p_{-t}/p_s,\qquad M=\mathcal M/p_s.
$$
Every even set of all 12V original coordinates is included; odd coefficients
vanish. With H_s=W+s, the scalar comparison B=(s+t)I obeys
2H_s-B=2W+(s-t)I>=0. The full-degree cofactor lemma inherited by #256 and
its all-N Green estimate give
$$
q_N(s):=\frac34+\frac1{Vs},\qquad
2^{-2k}|p_I(-t)|\le(3q_N(s)/4)^k p_s.
$$
Thus
$$
-1\le P\le1,\qquad |P|\le M\le1.                    \tag{1}
$$
Here q_N(s)<=3/4+1/c<=4/3. For c=4 the source-pair factor is at most 3/4.
Physical zero Pfaffians and the fully saturated coefficient are retained.
Actual transport/contact maps can be inserted before the envelope, with
their original coefficient norm; (1) does not declare that full physical
dictionary uniformly bounded in scale.

The signed target is exactly
$$
\mathbb E_{\mu_s}P=Z_{-t}/Z_s,\qquad
\frac{\mathbb E_{\mu_s}M}{\mathbb E_{\mu_s}P}
=\frac{\int e^{-\beta S}\mathcal M\,dH}{Z_{-t}}.       \tag{2}
$$

## 2. A dimension-independent conditional density bound

Fix one oriented fundamental link ell, and condition on every other link
xi. Its original pure-gauge conditional heatbath is
$$
q_\beta(du\mid\xi)=
\frac{\exp(\beta h_\xi\cdot q(u))}
     {Z_{\rm hb}(\beta|h_\xi|)}\,dH(u),\qquad |h_\xi|\le6,       \tag{3}
$$
where q(u) is the unit quaternion of u. The six incident plaquettes give
S_ell=6-h_xi dot q(u), with the remaining action independent of u.
The vector h_xi is the literal sum of the six staples, with the quaternion
conjugation appropriate to this scalar product. No fundamental gauge
factor is removed.

The exact positive-fermion conditional law is
$$
\mu_s(du\mid\xi)=w_\ell(u,\xi)q_\beta(du\mid\xi),\qquad
w_\ell=\frac{p_s(u,\xi)}
 {\int p_s(v,\xi)q_\beta(dv\mid\xi)}.                         \tag{4}
$$
In particular the conditional expectation of w_ell is one.

For every exterior xi and two compact link values u,v,
$$
K_N^{-1}\le\frac{p_s(u,\xi)}{p_s(v,\xi)}\le K_N,\qquad
K_N=(1+2q_N(s))^4
\le K_c:=\left(\frac52+\frac2c\right)^4.                       \tag{5}
$$
Consequently
$$
K_N^{-1}\le w_\ell\le K_N,\qquad
\frac{\operatorname*{ess\,sup}_{u}w_\ell}
     {\operatorname*{ess\,inf}_{u}w_\ell}\le K_N.
                                                                    \tag{6}
$$
For c=4, K_c=81, uniformly on the entire physical mass interval and all N>=3.
These are actual conditional bounds, not a guessed normalization or a
bound inferred from a small lattice.

### Proof of (5)

Write R(u)=Ad(u). The difference of two SO(3) rotations has rank at most two
and norm at most two. On the two endpoint sites the original Wilson update is
$$
\Delta D=
\begin{pmatrix}
0&-P_\mu^-\otimes\Delta R\\
-P_\mu^+\otimes\Delta R^T&0
\end{pmatrix},\qquad P_\mu^\pm=(1\pm\gamma_\mu)/2.
$$
The temporal seam can multiply both off-diagonal blocks by the inherited
sign and does not change the argument. After multiplication by the original
charge matrix,
$$
\Delta A=C\Delta D=
\begin{pmatrix}0&F\\-F^T&0\end{pmatrix},\qquad
\operatorname{rank}F\le4,\quad \|F\|\le2.
$$
A singular-value decomposition of F writes Delta A as at most four skew
rank-two pairs with singular coefficients at most two. Each vector in
these pairs is a unit vector supported at one endpoint site, not a
two-site vector with a spurious extra metric factor.

The heat-path comparison gives the block-operator diagonal bound
(H_s^{-1})_{xx}<=q_N(s)I on spin and color. Strict accretivity factors
A_s^{-1}=H_s^{-1/2} K H_s^{-1/2}, up to the commuting charge unitary,
where ||K||<=1. The determinant exterior-product bound and Hadamard give
absolute Pfaffian contractions of 2j such endpoint vectors at most q_N(s)^j.
Expand the finite Pfaffian update: its ratio is at most
product_{j=1}^4(1+2q_N(s)). Positivity of both Pfaffians and exchanging
u and v prove (5). This proof never inverts the physical negative-mass matrix.

## 3. A normalized same-witness decomposition and its remaining signed term

Let mu_s,out denote the actual exterior marginal of mu_s, and define
$$
d\nu_\ell(\xi,u)=d\mu_{s,\rm out}(\xi)\,q_\beta(du\mid\xi).
$$
This is a probability, and (4) proves exactly
$$
d\mu_s=w_\ell d\nu_\ell,\qquad
\mathbb E_{\nu_\ell}w_\ell=1,\qquad
\frac{\mathbb E_{\nu_\ell}(w_\ell M)}
     {\mathbb E_{\nu_\ell}(w_\ell P)}
=\frac{\int e^{-\beta S}\mathcal M\,dH}{Z_{-t}}.        \tag{7}
$$
The outer law is the actual marginal, including its partition function.
This formula does not replace it by a flat or fixed-terminal law.
The same-reference normalized-box bridge can therefore use the proved
a=1/K_N,b=K_N, conditionally in xi or under nu_ell, with f=-P and f=M-rP.

There is a stronger actual one-sided tail from the range ratio and normalization:
for 1<=r<=K_N, almost surely in xi,
$$
q_\beta(w_\ell\ge r\mid\xi)
 \le\frac{K_N-r}{r(K_N-1)},\qquad
\int_{\{w_\ell\ge r\}}w_\ell\,dq_\beta
 \le\frac{K_N-r}{K_N-1}.                              \tag{8}
$$
Indeed if w_ell>=r anywhere then its infimum is at least r/K_N.
Combining that fact with its unit mean gives both bounds.
These tails concern the actual normalized fermion reweighting.

They do not determine its correlation with negative P or with source excess.
For example, using only the range ratio, the universal total-variation
budget is
$$
\mathbb E_{\nu_\ell}(w_\ell-1)_+
 \le\frac{\sqrt{K_N}-1}{\sqrt{K_N}+1}.
$$
For each fixed exterior xi, let m=essinf_u w(u,xi); then w lies in
[m,K_N m] on that conditional space. The chord bound for (w-1)_+ and
the conditional identity E(w|xi)=1 give
(1-m)(K_N m-1)/[(K_N-1)m]. Maximizing over 1/K_N<=m<=1 gives the value
at m=1/sqrt(K_N), and averaging over the actual exterior marginal proves
the displayed bound. A global endpoint ratio K_N across different
exteriors is not asserted; only the global interval [1/K_N,K_N] is known.
Using this as an absolute error for a signed observable |P|<=C gives
an error at most 2C(sqrt(K_N)-1)/(sqrt(K_N)+1).
Even at the smallest certified q_N limit 3/4, that error budget is
42C/29>C. For the uniform c=4 constant it is 8C/5.
This particular blind absolute-error certificate cannot establish a
positive denominator whose unweighted mean is at most C. It is a
failure of the supplied envelope, not evidence that the actual mean is
nonpositive.

The required sharper supplier is the actual signed conditional moment,
or the joint one-sided loss such as
E_nu[(w_ell-1)(-P); P<0] together with the positive-sector change.
A product of the linkwise comparison constants gives only the global
bound K_c^{4V} for p_s's oscillation, with logarithmic cost O(V).
It does not beat #256's ramp cost O(Vt^{5/2}).

## 4. New one-sided loss bound for the original certified negative patch

For the Haar-normalized SU(2) heatbath, put kappa=beta|h|. Its maximum
density obeys
$$
\sup_q\frac{e^{\kappa q_0}}{Z_{\rm hb}(\kappa)}
 \le20(1+\kappa)^{3/2}.                              \tag{9}
$$
To see this, integrate over 0<=theta<=(1+kappa)^(-1/2), where
cos(theta)>=1-theta^2/2 and sin(theta)>=2theta/pi. The resulting
normalizer is at least
e^{kappa-1/2}8/[3pi^3(1+kappa)^{3/2}].
The reciprocal prefactor is less than 20, using pi<22/7 and sqrt(e)<5/3.

A fundamental operator-norm ball of radius epsilon<=1 has Haar probability
at most 2epsilon^3: theta=2arcsin(epsilon/2)<=2epsilon and
(2/pi) integral_0^theta sin^2(v)dv <=16epsilon^3/(3pi)<2epsilon^3.
For c=4 and beta=4 log N, (6),(9) give, for every exterior,
$$
\mu_s(U_\ell\in B_\epsilon(U_\ell^0)\mid U_{\ne\ell})
 \le d_N:=3240(1+24\log N)^{3/2}\epsilon^3.             \tag{10}
$$
No independence is asserted. Iterating these uniform full-conditional
bounds proves for the original product neighborhood
$$
\mu_s(\mathcal B_\epsilon)\le d_N^{\,4V}.               \tag{11}
$$

Now retain the original #256 negative-patch input, without rerunning its
inertia certificate:
$$
N=432,\quad V=34828517376,\quad
t_0=9820671690445/10^{17},\quad
\epsilon=9/3200000000000000.
$$
That patch is negative at the stated mass and keeps the original thermal
seam. Since log(432)<7, (10) is at most
3240*13^3*epsilon^3<10^{-36}. Hence
$$
\mu_s(\mathcal B_\epsilon)
 <10^{-5015306502144}.                                \tag{12}
$$

This can be normalized by the **actual signed physical partition**.
The inherited original thermal transfer comparison between masses -t and
s=t+4/V gives
$$
\frac{Z_{-t}}{Z_s}
 \ge\left(\frac{1-t}{1+s}\right)^{6V}
 \ge \exp\left[-\frac{12Vt+24}{1-t}\right].
$$
At t=t0 the final exponent is less than 42000000. Uniformly over the
entire original negative mass interval 0<=t<=1/2592 it is less than
162000000. Combining (1),(12), and e<10 proves, at beta=4 log432,
$$
\boxed{\quad
\frac{\int_{\mathcal B_\epsilon}e^{-\beta S}(-p_{-t})_+\,dH}
     {Z_{-t}}
\le
\frac{\int_{\mathcal B_\epsilon}e^{-\beta S}\mathcal M\,dH}
     {Z_{-t}}
<10^{-5000000000000},\qquad 0\le t\le1/2592.
\quad}                                                \tag{13}
$$
This is a bound on the entire previously certified product patch in the
original interacting law throughout the allowed negative mass interval.
The patch is known to be wholly negative only on the inherited tiny
interval around t0; the upper bound for its negative part is valid at
every displayed t without that sign premise. It does not bound the rest
of the negative sector, and {p<0} cannot be replaced by this patch.
Its small weight explains quantitatively why the pointwise sign
certificate and its known neighborhood do not supply the full signed loss.

For a complete physical source/contact dictionary with envelope M_T,
retain its actual factor kappa_B=sup_{B_epsilon}(M_T/p_s). The corresponding
patch bound is kappa_B times 10^(-5000000000000). No bound kappa_B<=1 is
asserted for that different dictionary; the actual rows, repeated
insertions, rescalings and contact coefficients remain unpaid unless
separately supplied.

## 5. Exact one-link moment interface

For fixed exterior xi, each canonical vacuum or complementary Pfaffian,
as a function on SU(2), is an even quaternion polynomial of degree at most
eight. Indeed the one-link skew update has rank at most eight, so its
Pfaffian expansion stops at four update pairs. Each adjoint entry is
quadratic in the unit quaternion. The assertion is on the unit sphere;
unconstrained ambient polynomial terms vanishing on that sphere need not
vanish identically.

After aligning h in (3) with the quaternion q0 axis, every needed monomial
moment is determined by
$$
H(q^\alpha)=0\quad\hbox{if some alpha_i is odd},\qquad
H(q^{2m})=\frac{\prod_{i=0}^3(1/2)_{m_i}}{(2)_{\sum m_i}},
$$
and
$$
\int q^\alpha e^{\kappa q_0}\,dH
 =\sum_{n=0}^{\infty}\frac{\kappa^n}{n!}H(q^{\alpha+ne_0}).
                                                               \tag{14}
$$
For a truncation at n=L with L+2>kappa, the absolute tail is at most
kappa^{L+1}/[(L+1)!(1-kappa/(L+2))].
The signed heatbath integral of the physical Pfaffian is therefore a
finite linear combination of certified moments; no absolute value is
inserted in that linear combination. Dividing it by the corresponding
positive p_s heatbath integral gives the exact conditional signed ratio
in (4). Its coefficients remain actual global Wilson cofactors depending
on xi. They have not been evaluated or bounded uniformly in this packet.

A physical source/contact multiplier of quaternion degree d_T raises the
degree budget to 8+d_T and must be retained. The source envelope M contains
absolute values and a maximum; its expectation is not obtained by taking
a maximum of signed coefficient expectations. Thus (14) identifies an
actual original-law next calculation, while (13) is the new completed
one-sided signed-loss estimate.

The new verifier checks the literal endpoint Wilson update, exact Haar
moments, the heatbath remainder constants, and the rational inequalities
giving (12)-(13). It imports only the existing gamma/quaternion arithmetic
definitions; it never calls the old finite-lattice verification routine.

Run the new certificate with `python3 -I -B verify_density_bounds.py`.
It checks 64 literal endpoint updates (including both seam signs), 495 exact
Haar sphere identities, and the complete rational inequalities for (12)-(13).
At the original negative field's temporal-link exterior with beta=4log432,
it also certifies 145.6422135857 < kappa < 145.6422135858 and
0.979613357 < E_heatbath[(hhat dot q)^2] < 0.979613358, using degree-320
Taylor sums with a proved remainder. These are pure-gauge one-link moments;
the global cofactor coefficients and fermion-weighted signed loss on the
complement of the known patch remain separate inputs.
