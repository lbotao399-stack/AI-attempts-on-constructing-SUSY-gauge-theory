# Signed spectator response on the original four-AP overlap lattice

This note proves three estimates for the regular U09 spectator sum. See the [source inventory](SOURCES.tsv) for the regulator and normalization.

* For each physical adjoint direction the signed far response satisfies (3), with a trace term and the covariant defect of the chosen generator. The defect vanishes exactly when that generator is parallel along every link. Admitted Cartan fields, including curved ones, have such a direction along the common Cartan axis.
* On flat Cartan fields the far bound improves to a power of $n\eta$ with
  **no volume prefactor**. Removing one momentum per charged color gives
  a uniform bound on every positive-order holonomy derivative of the log
  of the remaining product. This gives a sharp normalized endpoint cost.
* Motion of masked labels requires their **individual** variations.
  A literal four-AP example defeats replacement by the variation of the
  sum. Stationarity gives a factor $T/4$ with the individual variations.

The proof below includes the analytic estimates. The last section identifies
the precise Lean coverage. All estimates keep the physical window and its
contacts separate from the auxiliary smooth far cutoff. No score change.

## 1. Exact split, including the derivative of the probe

Use the finite input of ActualFiniteSU2OverlapU01 and the even mass
polynomial of spectral_mass, on components where the kernel dimension is
divisible by four. A factor counts a quartet of singular values, with
repeated factors kept. The real endpoints can be padded into quartets
since the total dimension is $12n^4$ and nonreal conjugate blocks have
dimension divisible by four. On a component with two residual zero
coordinates modulo four the even polynomial coefficients vanish by mass
parity. No assertion about the presence of such components is needed.

Write $x=m^2\in[0,1]$, $r_j=1-c_j^2$, $a_j=x+(1-x)c_j^2$,
$P=\prod a_j$, $w_j=r_j\prod_{k\ne j}a_k$ and
$w_{jk}=r_jr_k\prod_{\ell\notin\{j,k\}}a_\ell$ for $k\ne j$.
Choose one fixed smooth profile $\theta$ valued in $[0,1]$, zero up to
1 and one from 2 on. Put $\theta_j=\theta(c_j/\eta)$ with $0<\eta<1/4$.
For a fixed smooth physical test $b_j=b(c_j/a)$, with lattice spacing $a$,
require only $b_j\theta_j=0$. One can include a differentiable external
weight in $b_j$ by the product rule. At every differentiability point,

$$
\begin{aligned}
(b_j w_j)' &=
 (b'_j r_j+b_j r'_j)\prod_{k\ne j}a_k
 + b_j r_j\sum_{k\ne j}(1-\theta_k)a'_k
                      \prod_{\ell\notin\{j,k\}} a_\ell
 + b_j w_j S,\\
S&=\sum_k\theta_k a'_k/a_k .
\end{aligned} \tag{1}
$$

The quotient is set to zero off the far support. Expand the product and
use $a_k\prod_{\ell\ne j,k}a_\ell=\prod_{\ell\ne j}a_\ell$ on that
support. The missing $k=j$ term has coefficient $b_j\theta_j=0$.
This proves (1) even at $x=c_k=0$. No derivative of $\theta$ enters this
partition of a derivative. The test derivative $b'_j$ does enter.
For a signed sum the last term is $S\sum_j b_jw_j$. In a labelwise
variation bound it costs $|S|\sum_j|b_j|w_j$.

For example if $|c'_j|\le v_j\sqrt{r_j}$, then $c_j^2\le a_j$ gives the
following bound on the absolute derivatives, summed over labels, with
$B_j=|b_j|$ and $M=\sum B_jw_j$,

$$
\sum_j |(b_jw_j)'| \le
\sum_j |b'_j|w_j
+2\sqrt{P M\sum_j B_jv_j^2}
+2(1-x)\sqrt{\left(\sum_j B_j w_j
                   \sum_{k\ne j}(1-\theta_k)^2 v_k^2\right)
             \left(\sum_j B_j\sum_{k\ne j,\ c_k<2\eta}w_{jk}\right)}
+|S|M . \tag{2}
$$

Indeed the unweighted self and spectator terms are bounded respectively
by $2v_j\sqrt{Pw_j}$ and $2(1-x)v_k\sqrt{w_j w_{jk}}$. Apply Cauchy
once over $j$ and once over ordered pairs. The numerator and denominator
of the physical law remain unchanged. In particular, there is no
replacement of a cofactor by a divided vacuum at a singular field.

Let $\Gamma$ be the grading, $H$ the literal Wilson kernel and
$A=\Gamma D=(\Gamma+\operatorname{sign}H)/2$. Then $A$ is Hermitian,
$A^2=D^*D$ and $\|A\|\le1$. Define the even function

$$
 f(s)=\int_0^{|s|}\theta(v/\eta)\,\frac{2(1-x)v}{x+(1-x)v^2}\,dv .
$$

Its integrand is zero near zero. Thus $S=\frac14\partial\operatorname{Tr}f(A)$.
This representation is differentiable through degeneracies and does
not require a moving choice of eigenvectors. It also defines the
spectral response on strata where the even coefficient is absent.

## 2. A bound for a physical, possibly noncommuting, twist

Fix axis $\mu$ and a sitewise traceless Hermitian fundamental generator
$L_z$. Write $Q_z$ for the Hermitian adjoint generator defined by
$\operatorname{Ad}(\exp(iuL_z))=\exp(iuQ_z)$ in the complexified color
space. Extend $Q$ diagonally in site and trivially in spin. The physical
path multiplies each positive $\mu$ link on the left by $\exp(itL_z/n)$.
All four spin seams are unchanged. Put $T_\nu$ for the original signed
shifts, $\|\cdot\|_1$ for unnormalized trace norm and

$$
 E_Q=\sum_{\nu=1}^4\|[T_\nu,Q]\|_1 .
$$

This quantity is local. Each summand equals four times the sum over sites
of the color trace norms of
$\operatorname{Ad}(U_{z,\nu})Q_{z+\nu}\operatorname{Ad}(U_{z,\nu})^*-Q_z$,
by right multiplication by $T_\nu^*$ and removal of the spin identity.

**Theorem.** At every configuration of nonzero original gauge density,
the derivative at $t=0$ in the physical direction above satisfies, for
every integer $k\ge1$,

$$
 |S_{\rm phys}|\ \le\
 C_k\|Q\|_1(n\eta)^{-k}
 + C\,\frac{E_Q}{n\eta^2}. \tag{3}
$$

Constants are independent of $n,x,\eta,U,Q$. The profile is fixed.
One may sum over axes by linearity. The estimate applies at each point
of a path by evaluating the instantaneous generator there.
A scalar phase by itself is generally outside the adjoint link group.
The following comparison accounts for that distinction.

### 2.1. Auxiliary periodic response

Form $H_s(t)$ by changing only $T_\mu$ to $e^{it/n}T_\mu$ and its
adjoint accordingly. Keep the original minus sign across the seam.
The unitary shifts still commute with spin, and all shift commutator
norms are unchanged. By ActualU1AdmittedPolarityU01 the original
commutator bounds are $1/40$. The WilsonFrame identities give
$H_s^2=1+P_++E$, $P_+\ge0$, $\|P_+\|\le48$, $\|E\|\le30/40$.
In particular the spectrum stays in
$1/2\le|\lambda|\le\sqrt{199/4}$, for **every** real $t$.
The same binomial series computes the sign. The physical path needs
this spectral gap locally at its base point only.

Let $A_s(t)=(\Gamma+\operatorname{sign}H_s(t))/2$ and
$\Phi(t)=\frac14\operatorname{ReTr}(Q f(A_s(t)))$.
For $V(z)=e^{2\pi i z_\mu/n}$ the forward hop at $t+2\pi$ is the
hop at $t$ conjugated by $V^*(\cdot)V$. On the last bond the ratio is
$e^{-2\pi i(n-1)/n}=e^{2\pi i/n}$ and the AP sign remains minus.
The other directions and $Q$ commute with $V$. This proves $2\pi$
periodicity, also for a general on-site insertion. Functional calculus
preserves conjugation, equivalently interpolate the function on the
finite union of the two spectra.

Use a fixed real smooth compactly supported function $h$ agreeing with
the sign on a neighborhood of the indicated spectral intervals.
In derivatives of $f$ one can subtract $f(1)$ and multiply the result
by a fixed smooth cutoff which is one near $[-1,1]$ and supported in
$[-2,2]$. Keep the notation $f$ for this extension in Fourier estimates.
For $g(s)=\int \widehat g(v)e^{ivs}\,dv$ write
$M_j(g)=\int |v|^j|\widehat g(v)|\,dv$. Then

$$
 M_j(h)\le C_j,\qquad M_j(f)\le C_j\eta^{-j}\quad(j\ge1).
 \tag{4}
$$

Indeed on $|s|\sim r\ge\eta$ up to unit scale, derivatives of $f$ of
order $l\ge1$ are $O_l(r^{-l})$. This follows by rescaling the
rational derivative on an annulus, using
$x+(1-x)s^2\ge s^2$ for $|s|\le1$. For the original primitive $f_0$ in §1, $f_0(s)-f_0(1)=\log(x+(1-x)s^2)$ for $|s|\ge2\eta$. In the compact extension $f=\chi(f_0-f_0(1))$, all derivatives falling on the fixed outer cutoff cost $O_j(1)$.
Partition the $j$th derivative into dyadic annuli. Rescaling each
piece to unit size gives a compactly supported function with its first
two derivatives and value bounded by $C_jr^{-j}$. The Fourier $L^1$
norm is bounded by this same order by two integrations by parts above
frequency one and the trivial bound below. Rescaling preserves this
norm and the geometric sum starts at scale comparable to $\eta$.

For a Hermitian matrix path $B$, differentiate $e^{ivB}$ by insertion
of $ivB'$ between the two unitary pieces at fractions $u,1-u$, integrated
over $0\le u\le1$. The formula follows by differentiating
$e^{iuvB(t+\epsilon)}e^{i(1-u)vB(t)}$ in $u$, integrating, dividing by
$\epsilon$ and taking the limit. Repetition gives for order $j$ a
finite sum bounded by constants times
$|v|^l\prod_{d=1}^l\|B^{(j_d)}\|$, with $j_d\ge1$, $\sum j_d=j$.
Each differentiated exponential introduces another insertion and a
subinterval of length at most one. This proves the bound by induction,
including repeated derivatives hitting the same insertion. Equation
(4) justifies integration and differentiation in these finite dimensions.

Since $\|H_s^{(j)}\|\le 2n^{-j}$ for $j\ge1$, applying this first to $h$
and then to $f$ yields $\|\partial^k f(A_s)\|\le C_k(n\eta)^{-k}$.
Thus $\sup|\Phi^{(k)}|\le C_k\|Q\|_1(n\eta)^{-k}$. Each positive-order
derivative vanishes somewhere in any closed interval of length $2\pi$
by Rolle's theorem. Centering the interval at a point of interest and
iterating the mean value bound gives
$|\Phi'(0)|\le\pi^{k-1}\sup|\Phi^{(k)}|$.

### 2.2. Transfer to the actual link direction

Use $X=H_s'(0)$ and $Y=H_{\rm phys}'(0)$. For the forward shift the
tangents are $iT_\mu/n$ and $iQT_\mu/n$, while for its adjoint they
are $-iT_\mu^*/n$ and $-iT_\mu^*Q/n$. Spin matrices commute with $Q$.
Consequently the literal stencil gives

$$
 \|X\|\le2/n,\quad
 \|Y-QX\|_1\le \|[T_\mu,Q]\|_1/n,\quad
 \|[H,Q]\|_1\le 2 E_Q. \tag{5}
$$

The forward defect cancels. In the backward term the coefficient
$-(1+\gamma_\mu)/2$ has norm at most one, and the adjoint commutator
has the same trace norm. This also verifies the orientation of the twist.

For any Hermitian $B$, writing $Dg_B$ for the matrix derivative, one has

$$
\begin{aligned}
 \|[g(B),Q]\|_1 &\le M_1(g)\|[B,Q]\|_1,\\
 \|Dg_B[Y]-Q Dg_B[X]\|_1
 &\le M_1(g)\|Y-QX\|_1+
 \tfrac12 M_2(g)\|[B,Q]\|_1\|X\| .
\end{aligned} \tag{6}
$$

For the first line differentiate $e^{isB}Qe^{i(v-s)B}$ in $s$ and
integrate from zero to $v$. For the second write $L=e^{iuvB}$,
$R=e^{i(1-u)vB}$. The integrand after removal of $iv$ is exactly
$L(Y-QX)R+[L,Q]XR$. Use the first calculation for $L$, the ideal
inequality $\|CZD\|_1\le\|C\|\|Z\|_1\|D\|$ and $\int_0^1 u\,du=1/2$.
This proof works also in operator norm.

At the sign layer (5) and (6) give, with
$X_A=Dh_H[X]/2$, $Y_A=Dh_H[Y]/2$,

$$
 \|X_A\|\le C/n,\quad \|Y_A-QX_A\|_1\le C E_Q/n,\quad
 \|[A,Q]\|_1\le C E_Q .
$$

At the test layer (4) and (6) therefore bound
$|S_{\rm phys}-\Phi'(0)|$ by $CE_Q/(n\eta^2)$. This proves (3).
The defect vanishes for the parallel generator on admitted Cartan links and for the jointly transformed generator on their gauge transforms. Even on identity links the alternating generator on an even lattice has a nonzero commutator. For a parallel generator of bounded norm and a scale bounded below by an inverse power of the logarithm of the side length, (3) gives arbitrary polynomial decay. The collar condition alone supplies no such rate for a general twist.

### 2.3. Actual speeds for the near terms and the physical test

For the same physical tangent, one can take in (2), at almost every
point on an even quartet stratum,

$$
 v_j=\frac{|c'_j|}{\sqrt{1-c_j^2}}\ \ (0<c_j<1),\qquad
 v_j=0\ \ (c_j=0,1),\qquad
 \max_j v_j\le \frac{\|Q\|}{n},\quad
 \sum_j v_j^2\le \frac{\|Q\|_2^2}{4n^2}. \tag{6a}
$$

Here $\|\cdot\|_2$ denotes Hilbert–Schmidt norm on the full spin,
site and color space. At differentiability points an endpoint height
has zero derivative by its range. For the interior estimates use
$V=2D-I=\Gamma\operatorname{sign}H$. The two spin projectors
$(1\pm\gamma_\mu)/2$ are orthogonal and commute with both $Q$ and
$T_\mu$. Up to a left unitary and the factor $1/n$, the physical
Wilson tangent is the sum of the two corresponding blocks of
$QT_\mu$ and $T_\mu^*Q$, with possible signs. Hence
$\|Y\|=\|Q\|/n$ and $\|Y\|_2=\|Q\|_2/n$.

In the fixed positive/negative splitting of $H$, the derivative of its
sign is off-diagonal by differentiating the square identity. Its upper
block $Z$ solves $H_+ Z-ZH_-=2Y_{+-}$ by differentiating commutation.
Thus $Z=2\int_0^\infty e^{-uH_+}Y_{+-}e^{uH_-}\,du$.
The product of the exponential norms is at most $e^{-u}$ by the
actual gap. This gives $\|V'\|\le2\|Y\|$ and
$\|V'\|_2\le2\|Y\|_2$, since the opposite block is the adjoint.

For an eigenvalue $\lambda$ of $V(t+h)$ take a unit eigenvector $e$.
Then $\|(V(t+h)-V(t))e\|$ dominates the distance of $\lambda$ to
the finite spectrum at $t$, by expanding $e$ in an orthonormal
eigenbasis there. For an interior height, the nearby eigenvalue at
$t$ has the same limiting phase. Locally $c=|\cos(\arg\lambda/2)|$,
so the distance divided by $|h|$ tends to $2v_j$ along the
corresponding height, for either conjugate phase. This argument
remains valid for a multiple height by taking the nearest old phase
for each perturbed eigenvalue. Each old height in that cluster is
the same, and sorting the heights supplies the derivatives used here.
Apply the operator bound to each vector, and sum squares over an
orthonormal eigenbasis at $t+h$ for the Hilbert–Schmidt bound. Four
copies per quartet give $16\sum v_j^2\le\|V'\|_2^2$, as claimed.

In particular the smooth physical derivative at $a=d/n$ costs at most
$\|Q\|\,|b'(c_j/a)|/d$ per unit cofactor, supported on the actual
test transition. This controls the speed even when the near eigenvalues
coalesce. It gives no bound on the mass carried by the transition.

## 3. Flat fields down to grid scale

Use constant $U_\mu=\exp(i\alpha_\mu\sigma_3/(2n))$. The spin seam
is $\tau=(\pi,\pi,\pi,\pi)$, so each effective momentum is
$(2\pi k+\tau+q\alpha)/n$ modulo $2\pi$, $q=0,\pm1$.
Both charged grids reduce by inversion to one twist
$u=\tau+\alpha\bmod 2\pi$ in the closed principal cube. At the faces
we choose a lift locally and keep its labels when differentiating.
With $W=\sum(1-\cos p_i)$ the literal stencil gives

$$
 R^2=(W-1)^2+\sum\sin^2p_i
 =1+2\sum_{i<j}(1-\cos p_i)(1-\cos p_j),\qquad
 c(p)^2=\tfrac12(1+(W-1)/R).
$$

Thus $R\ge1$ and zero occurs only at the origin. Near zero
$c(p)^2=|p|^2/4+O(|p|^4)$. Globally $c(p)$ is comparable to distance
from zero on the torus, with derivatives of order $l$ bounded by
$C_l |p|^{1-l}$ near zero off the origin, by rescaling the smooth
quadratic zero on annuli. Each momentum and charge contributes four
spin coordinates, hence one massive factor $x+(1-x)c^2$.

**Flat estimate.** Set
$G(u)=\sum_k f(c((2\pi k+u)/n))$ for one charge. For all $j\ge1$
and integers $L>4+j$,

$$
 \|\partial_u^j G\|_\infty\le C_{L,j}(n\eta)^{4-L}. \tag{7}
$$

Indeed $g(p)=f(c(p))$ is constant on the inner region. Its derivatives
of order $L$ are bounded by $C_L |p|^{-L}$ outside a ball of radius
comparable to $\eta$. Their **integral** is at most
$C_L(1+\int_{c_0\eta}^1 r^{3-L}\,dr)\le C_L'\eta^{4-L}$,
including the smooth transition. Integration by parts in a largest
frequency component gives
$|\widehat g(m)|\le C_L\eta^{4-L}|m|^{-L}$ for $m\ne0$.
Summing the finite grid annihilates every frequency except $n\ell$,
which carries $n^4 e^{i\ell\cdot u}$. Taking $j$ derivatives
removes the constant mode and costs at most $|\ell|^j$.
The series is absolutely summable since $L-j>4$. This proves (7).
Both charged contributions add and the neutral one is stationary.
This is a bound in total holonomy units. A per-link angle derivative
costs an additional factor $n$.

**Unsmoothed spectator product.** Let $P_*(x)$ be the product at
identity links with the original four AP signs. Define $P_{\rm rest}$
by removing just the $k=0$ factor of each reduced charged grid, retaining
the neutral grid. Then, uniformly on the chosen cube,

$$
 \|\partial_u^j\log P_{\rm rest}\|\le C_j\quad (j\ge1),\qquad
 \frac{P_{\rm rest}(u,x)}{P_*(x)}\asymp (x+n^{-2})^{-2}.
 \tag{8}
$$

To see this, each retained charged momentum has distance at least
$\pi/n$ from zero, since at least one index is nonzero modulo $n$.
Choose $\eta=\kappa/n$ with a sufficiently small fixed $\kappa>0$.
On every retained label $f(c)$ differs from the true log factor by
a constant. In (7) remove the single smoothed $k=0$ contribution.
Each positive-order derivative of that contribution is $O_j(1)$
by the chain rule on the transition and exterior and constancy on
the interior. Hence the derivative bound in (8) holds even at $u=0$.
At $u=\tau$ each omitted factor is comparable to $x+n^{-2}$.
Integrate the first derivative across the bounded cube to prove the
second assertion. Inversion makes the remaining product even around
$u=0$. Its log gradient is therefore $O(|u|)$ and its log increment
from zero is $O(|u|^2)$ by the second derivative bound. The estimate
concerns a ratio. It gives no volume-independent positive lower
bound for the unnormalized product.

The scalar determinant comparison in thermal_flat_determinants
already bounds certain zeroth-order ratios at zero mass. Here the
integral derivative argument works directly on the overlap symbol
for every $x\in[0,1]$, all positive derivative orders and the actual
four-AP grid.

### A sharp cost of smoothing the physical endpoint

Take the massless line $u=(s,0,0,0)$, $0<s<s_0$ for fixed sufficiently
small $s_0$. The two resonant heights are exactly $c=\sin(s/(2n))$.
Set $y=nc$, so $dy/ds=\cos(s/(2n))/2$ is bounded above and below
by positive constants. This is physical height up to the fixed period
factor when $a=d/n$. Choose $0<b$, $0<\delta\le b$ with $b+\delta$
below the uniform isolation radius in $y$ and inside this chart.
Put $q_*=b/n$. The sum of the two active first cofactors is
$2(1-c^2)c^2P_{\rm rest}$. Thus the normalized weight obeys

$$
 W(s)=q_*^2\,2(1-c^2)c^2P_{\rm rest}(u,0)/P_*(0)
       \asymp b^2 y^2,\qquad
 |\partial_s W|\le C b^2 y . \tag{9}
$$

The derivative bound follows by (8) and $|s|\asymp y$.
In particular the jump when deleting the pair at $y=b$ is of
order $b^4$. For **any** smooth majorant equal to one through $b$
and zero from $b+\delta$ onward,

$$
 \sup_{b<y<b+\delta} W\,|\partial_s\chi(y(s))|\ \ge c_1 b^4/\delta ,
 \qquad \int_{b<y<b+\delta}W|\partial_s\chi|\,ds\ \ge c_2 b^4.
 \tag{10}
$$

These follow from the mean value theorem and total variation at least
one. A fixed smooth monotone step rescaled to this interval attains
both orders. The gauge weight on this path is the positive constant
$g(I)$. It cancels if comparing to $g(I)P_*(0)$. No replacement
of the actual Haar partition function by $P_*(0)$ is made. Equations
(9) and (10) are deterministic, reference-normalized statements.

At the original charged normalization $q_N$, still dividing by the flat reference $P_*(0)$, multiply (9) and both costs in (10) by $(n q_N/b)^2$. The jump then has order $(nq_N)^2 b^2$ and the optimal peak derivative cost has order $(nq_N)^2 b^2/\delta$. At fixed period $d$ the cited height estimate gives $nq_N\asymp d/(1+N)$. An original Haar average would additionally require the true density, support mass and denominator.

For general complex signed data $z_j$ in a sharp test $[a_0,b_0]$,
a majorant of modulus at most one equal to one on the closed interval
and zero outside its open $\delta$ enlargement incurs error at most

$$
 \left|\sum_j(\mathbf1_{[a_0,b_0]}(y_j)-\chi(y_j))z_j\right|
 \le \sum_{y_j\in(a_0-\delta,a_0)\cup(b_0,b_0+\delta)} |z_j|.
 \tag{11}
$$

This follows by restricting to the two exterior collars before applying
the triangle inequality. For a strict endpoint its atom must also be
retained if the smooth majorant equals one there. Positive-height tests
exclude zero separately. Formula (11) cannot remove a prescribed
contact or change its order.

## 4. A failure of total variation after summing labels

Here is an actual admitted configuration family. Take even $n\ge4$,
$\alpha=(\pi,\pi,\pi,t)$, and vary $t$ through zero. All plaquettes
are identity. At zero, each charged grid has two lowest momenta
$(0,0,0,\pm\pi/n)$. For small positive $t$ the four lowest quartets
split into two doublets of squared heights

$$
 a_\pm(t)=\tfrac12(1-\cos((\pi\pm t)/n)).
$$

There is strict separation from the rest at $t=0$. For $W<1$ the
formula above gives $c^2\ge W/2$, and for $W\ge1$ it gives $c^2\ge1/2$.
Every other momentum has $W>1-\cos(\pi/n)$, including the neutral grid.
Continuity preserves isolation for small $t$. Fix a smooth majorant
one on the low interval through the split and zero before the other
heights. The vacuum $P(t)$ is analytic, positive near zero and even
by reflection of the last coordinate. With constant positive gauge and
normalization factors suppressed, the two weights are exactly

$$
 V_\pm(t)=2P(t)(1/a_\pm(t)-1),\quad
 V_-'(0)=-V_+'(0)=
 \frac{2P(0)\sin(\pi/n)}{2n\,a_+(0)^2}>0 .
$$

Fix the ordered labels and evaluate the closed mask $c\le\sin(\pi/(2n))$ at terminal time $t>0$. It selects the lower doublet. Apply that same mask to both weights. Its increment is $V_-(t)-V_-(0)=v t+O(t^2)$ with $v=V_-'(0)>0$, whereas the increment of $V_-+V_+$ is $O(t^2)$. Both initial doublets have the same weight, so the choice of tied labels is immaterial. Equivalently compare $t$ with $2t$ for small positive $t$. This rules out a pointwise bound by any fixed multiple of the absolute change of the sum. It leaves the integrated estimate open.

## 5. Repair by stationarity before the good-set split

Let $W_j\ge0$ include the gauge density, exact fixed normalization,
smooth active majorant and undivided first cofactor. Use fixed ordered
labels and let $m_j$ be the desired measurable terminal mask in $[0,1]$
supported where the majorant equals one. Let $\phi_t$ be a product-Haar
preserving autonomous flow with absolutely continuous label weights
along orbits. A fixed choice of the site generators above gives such a
Haar flow by left translation. A field-dependent choice in (3) is valid
pointwise and would need a separate stationarity argument here.
Write

$$
 \Lambda=\int\sum_j m_jW_j,\quad M=\int\sum_j W_j,\quad
 D_{\rm lab}=\int\sum_j|\dot W_j|,\quad B=\int_{G^c}\sum_j W_j.
$$

All integrals here are with respect to the same unweighted Haar measure.
Assume finite displayed quantities and that for every starting point
in $G$ the time average on $[-T,T]$ of each $m_j\circ\phi_t$ is at
most $\rho\in[0,1]$. The bad mass includes all starting points that
fail coverage, even for labels entering the target later. Then

$$
 \boxed{\displaystyle
 \Lambda\le \rho M+(1-\rho)B+\tfrac T4 D_{\rm lab}.} \tag{12}
$$

Indeed put $d_j=W_j\circ\phi_t-W_j$. For the same terminal masks on
both terms,

$$
 2\sum_j (m_j\circ\phi_t)d_j\le \sum_j |d_j|+\sum_j d_j .
$$

Integrate over the **whole** space. The signed sum integrates to zero
by stationarity. The integral of the sum of absolute values is at most
$|t|D_{\rm lab}$ by absolute continuity, Fubini and stationarity.
The cost is thus at most $|t|D_{\rm lab}/2$. Only now split the
frozen-weight average into $G$ and its complement. Integrating over
$[-T,T]$ gives (12). The half in the fixed-time inequality is sharp
for opposite increments and a mask selecting the positive increment.

In `quarter_transport` take $F(t)$ to be half the sum of the two integrals of $\sum_j(m_j\circ\phi_{\pm t})W_j$ against Haar. The two fixed-time bounds give $\Lambda\le F(t)+tD_{\rm lab}/2$ for $0\le t\le T$. The symmetric coverage hypothesis gives $\int_0^T F\le T[\rho(M-B)+B]$.
No optimality of the final time-averaged constant over all flows is
needed. A bound on $\int|\partial_t\sum W_j|$ alone cannot be
substituted by this argument. Nor is a pathwise average derivative
automatically weighted by $T/2$ without integration over starting points.

At fixed $n$ the AC assumption holds for the gauge-only smooth weight
in (1). On the compact closure of the positive-density locus the
Wilson gap persists by continuity. In a neighborhood of this compact
set the sign is smooth and the ordered singular heights are Lipschitz
by the singular-value perturbation inequality. Group sorted copies in
quartets on the even components, and take zero even weight where mass
parity rules it out. Parity is locally constant in the gapped locus by
the index and conjugate degeneracy. The original smooth gauge density
vanishes outside its support and the product extends by zero away
from that neighborhood. This yields locally Lipschitz weights and AC
on smooth orbits. Differentiating $g\,b_j w_j$ costs the gauge product
derivative $|g'|\,|b_j|w_j$ in addition to $g$ times (2). Additional
discontinuous retained marks require their own jump contributions.
The fixed fundamental gauge collar, the auxiliary spectral transition
and the exterior physical endpoint collars serve distinct purposes.

## 6. Verification and scope

The [source inventory](SOURCES.tsv) records the public inputs. The [combined replay](../REPLAY.md) covers the ten modules below.

| Module suffix | Checked result |
|---|---|
| SignedCofactor | Exact product derivative (1), including a moving factor and zeros |
| SignedProbe | Joint import, squared-height mass polynomial, signed sum and near-subtracted remainder with explicit twist defect |
| APSeam | Actual minus on wrap, charged phase around a cycle, matrix intertwining and inserted trace |
| TwistCancellation | Centered slope with endpoint discrepancy and all-order periodic cancellation |
| WilsonProbe | Intertwining through the Wilson axis, convergent series and finite spectral polynomial, and an inserted derivative estimate |
| Duhamel, FourierDefect | Contractive exponential commutator, insertion error and integrated first and second moment bounds in algebra norm |
| EndpointCollar | Complex sharp-window recovery, mean-value cost, resonant weight positivity and lower bound |
| APExchange | Exact trigonometric branch splitting and opposite derivatives for a differentiable even positive vacuum |
| LabelTransport | Integrated moving mask, the sharp two-label example and the time average giving (12) |

The scalar twist enters through an unsigned forward hop in `apForward`, which inserts the original seam once. The auxiliary trace is periodic. In `signed_remainder` the derivative bound and the difference between the physical far sum and the inserted derivative are inputs to the estimate. For order $k\ge1$ in (3) use Lean index $k-1$. The analytic argument in §§2.1–2.2 supplies these bounds for the literal stencil. The algebra-norm lemmas do not by themselves supply the trace-ideal estimate.

The identification of the physical stencil, finite spectral interpolation,
functional calculus, trace-ideal extension of (6), Fourier moment estimates,
the speed proof (6a), uniform constants in (3) and (7)–(10),
isolation and evenness in the example, and the AC and coverage applications in (12) are mathematical arguments
above. They are not claimed as a full kernel replay of U01 or U09.

**Residual.** For general configurations (3) still needs a small
original cofactor-weighted covariant defect, or a different control
of the physical signed response. Neither flat estimates nor a single
smooth test give the required original-law bounds on the near ordered
cofactors, gauge derivative, weighted moving endpoint terms, coverage
and masks, or the full contact and selected-cutoff family. The
reference ratio in (8) does not control the original denominator.
No occupancy theorem, exchange of physical limits, or absolute
vanishing of the uncut low correlation is asserted.
