# The compact SU(3) measure and the full octet source polynomial

OpenAI Codex, 2027-01-01. Sections 1–6 treat A01–A08 and B01.
The transfer inputs at the [baseline](../CONTRACT.md) are the conventions
in [the spin prescription](../../milestones/overlap_spin_1_12.md),
[the four spin matrices](../../research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
and the arguments in
[the weight](../../research/overlap_adjoint_20261205/gauge_weight.md)
and [the Majorana law](../../research/overlap_adjoint_20261205/measure_and_chiral.md).
Here are the full replacements including the gap calculation.

## 1. Variables and densities

Let $\Lambda=\prod_{\mu=1}^4\mathbb Z/N_\mu$, all $N_\mu\ge2$ even,
$V=\prod N_\mu$, spacing $a$. A positive link $U_\mu(x)\in SU(3)$
transports from $x+\hat\mu$ to $x$, and reversal takes the inverse.
Use the product of probability Haar measures on the $4V$ links,
periodic identification, and one plaquette
$P_{\mu\nu}=U_\mu(x)U_\nu(x+\hat\mu)U_\mu(x+\hat\nu)^*U_\nu(x)^*$
for each $x,\mu<\nu$. Take zero theta, no restriction on components,
and no center background in vacuum correlations. Choose traceless
Hermitian $t^a$, $2\operatorname{tr} t^at^b=\delta^{ab}$, in the order
of the Gell-Mann matrices divided by two. On this real space conjugation
has matrix $R(U)_{ab}=2\operatorname{tr}(t^aUt^bU^*)$. It is orthogonal
by trace invariance, of determinant one by connectedness, and center blind.
The complexification contains all eight colours.

Put $s(u)=\operatorname{tr}[(1-u)^*(1-u)]=6-2\Re\operatorname{tr}u$ and
$b(t)=e^{-1/(1-t)}$ for $t<1$, zero otherwise. Define
\[
 f(u)=b(240^2 s(u)),\quad w(u)=\int f(v)f(u^{-1}v)\,dv,\quad
 W_\beta(u)=e^{(\beta/3)\Re\operatorname{tr}u} w(u),\quad
 G_\beta(U)=\prod_p W_\beta(P_p),\qquad \beta\ge0.
\]
In the standard Wilson convention $\beta=6/g_0^2$ for $\beta>0$.
Indeed $\Re\operatorname{tr}\exp(iX)=3-\operatorname{tr}X^2/2+O(|X|^4)$.
We retain the constant in the exponential and the entire extra factor
$w$. Its effect on running is a separate problem.

The fundamental trace can be complex. The real part is the mean of
the character and its conjugate, both Gram kernels on pairs $u_i^{-1}u_j$
by the matrix-entry inner product. Tensor powers and the uniformly
convergent exponential series preserve positive type. The convolution
is the Gram kernel of $v\mapsto f(u_i^{-1}v)$, so $W_\beta$ is of
positive type too. All three functions are central, real, nonnegative,
inversion invariant and smooth, by flatness of $b$ at 1, compactness
and Haar invariance. In particular $w(1)>0$. This establishes a property
of the gauge kernel only.

If $w(u)>0$, the two Hilbert–Schmidt distances to identity in its
integrand can simultaneously be made less than $1/240$. By the triangle
inequality $\|1-u\|_{\rm op}\le\|1-u\|_{\rm HS}<1/120$.
On the closed support allow equality. For every complex colour $Y$,
\[
 uYu^*-Y=(u-1)Yu^*+Y(u^*-1),\qquad
 \|1-R(u)\|_{\rm op}\le2\|1-u\|_{\rm op}.
\]
Thus the represented cap is $1/60$. These statements hold verbatim for
corrected plaquettes $z^{-B_p}P_p$, $z=e^{2\pi i/3}$, since $R(z)=1$.

## 2. The kernel on the entire support

Order site, spin and colour lexicographically. Impose an AP sign on the
wrapping forward hop in each direction and on its reverse. Let $T_\mu$
denote the signed forward shift with matrix $R(U_\mu(x))$. The spin
matrices are
\[
 \gamma_j=\begin{pmatrix}0&-i\sigma_j\\i\sigma_j&0\end{pmatrix}
 \quad(j=1,2,3),\qquad
 \gamma_4=\begin{pmatrix}0&I\\I&0\end{pmatrix},\quad
 \Gamma=\gamma_1\gamma_2\gamma_3\gamma_4=\mathrm{diag}(I,-I).
\]
Here $\sigma_j$ are Pauli matrices. Write $J=\mathrm{diag}(i\sigma_2,i\sigma_2)$,
$C=-J\Gamma$. Direct multiplication gives $\gamma_\mu J=J\bar\gamma_\mu$,
$J^2=-1$, $C^T=-C$, $C^*C=1$. Put
\[
 A_\mu=1-(T_\mu+T_\mu^*)/2,\quad B_\mu=(T_\mu-T_\mu^*)/2,\qquad
 X=-1+\sum_\mu(A_\mu+\gamma_\mu B_\mu),\quad H=\Gamma X,
\]
\[
 D=(1+\Gamma\,\mathrm{sign}\,H)/2,\qquad D_m=m+(1-m)D,\qquad m\ge0 .
\]
The polar sign is the ordinary Hermitian spectral sign. $X^*=\Gamma X\Gamma$
and $H$ is Hermitian. Each directed hop and its inverse differ in ordering
with a transverse hop by at most the represented plaquette cap $e$
in operator norm, by factoring out the unitary endpoint transports.
Seam signs are flat. The same estimate holds for mixed commutators of
$A,B$ by averaging. It suffices here that the four shifts are unitary
with mutual commutators bounded by $e$, since inversion preserves the bound.

In $H^2=X^*X$, $A_\mu^2-B_\mu^2=2A_\mu$. The other terms besides 1 are
six anticommutators of distinct $A$'s, twelve ordered
$\gamma_\nu[A_\mu,B_\nu]$ and six $-\gamma_\mu\gamma_\nu[B_\mu,B_\nu]$.
With $L=1-T_\mu$, $A_\mu A_\nu=L^* A_\nu L/2+L^*[L,A_\nu]/2$.
The first term is positive and the error is bounded by $e$.
Pairing with the adjoint gives
\[
 H^2\ge (1-30e)I\ge I/2,\qquad \|H\|\le7.
\]
For the upper bound write $X=3-\sum_\mu(P_\mu^-T_\mu+P_\mu^+T_\mu^*)$
with orthogonal spin projections $(1\pm\gamma_\mu)/2$.
Each summand is unitary. On the open neighbourhood with corrected
fundamental defects below $1/100$ the lower bound is $2/5$.

For $q=97/98$, use
\[
 \mathrm{sign}\,H={H\over7}\sum_{j\ge0} {\binom{2j}j\over4^j}
                         (1-H^2/49)^j.
\]
The tail after $j=k$ has norm at most $98 q^{k+1}$ and each term
has range $2j+1$ on the periodic graph. At distance $r\ge1$ the
$D$ block is bounded by $49q^{\lceil(r-1)/2\rceil}$, at zero by 1.
The off-diagonal bound for $D_m$ has the extra factor $|1-m|$.
All coefficients have finite-range approximants using only actual
links on paths of the displayed lengths. For any fixed number of
link derivatives the same series converges on the larger domain
with $q$ replaced by $1-(2/5)/49$, losing at most a polynomial in
$j$ and a fixed number of powers of the new $q$. Indeed a marked
hop has bounded matrix norm for unit generators, each derivative
chooses one of at most $2j+1$ factors, and untouched powers retain
the norm bound. The constants are independent of box size.

At identity links let $p_\mu=(2k_\mu+1)\pi/N_\mu$ and write
$h=\sum(1-\cos p_\mu)-1$, $s_\mu=\sin p_\mu$, $R_p^2=h^2+|s|^2$.
The symbol is $(1+(h+i\gamma\cdot s)/R_p)/2$. Its singular values
are $\sqrt{(1+h/R_p)/2}$. They vanish on the Brillouin torus only
at $p=0$ since every other corner has $h>0$. Near zero
$D=i\gamma\cdot p/2+O(|p|^2)$ and $D^{-1}=-2i\gamma\cdot p/|p|^2+O(1)$.
The canonical free field in position units is
$\psi=\lambda/(\sqrt2\,a^{3/2})$, with the sign of the action fixed
below. The free bare mass in that scaling is $2m/a$ to leading order
as $m\to0$. No interacting mass identification follows from this pole.

## 3. One Grassmann integral

Take $32V$ generators $\lambda$, integral of their increasing product
equal to one, and weight $\exp(\lambda^T M_m\lambda/2)$, $M_m=CD_m$.
The action is minus this exponent. Real shifts, the spin identities and
the real functional calculus imply $D_mJ=J\bar D_m$ and
$D_m^*=\Gamma D_m\Gamma$. Consequently $D_m^TC=CD_m$, $M_m^T=-M_m$,
and $\overline{M_m}=J^TM_mJ$. Berezin expansion gives the polynomial
$\mathrm{Pf}\,M_m$, real since $\det J=1$. At $m=1$ each spin block
has Pfaffian $-1$. Interchanging spin and colour order has sign
$(-1)^{\binom42\binom82}=1$ per site, so $\mathrm{Pf}\,C=(-1)^{8V}=1$.

The unitary $\Gamma\,\mathrm{sign}\,H$ gives
$\min(m,1)\le s_i(D_m)\le\max(m,1)$ by the two triangle inequalities.
At each field the real Pfaffian continues without a zero from $1$ to
every $m>0$. It is therefore positive there and nonnegative at zero.
This fixes all component signs without a path in gauge space. The same
polynomial defines negative mass continuation without a positivity claim.
At $m=0$ the normal $D$ splits into kernel and image orthogonally.
These are also $C$-orthogonal by $D^TC=CD$, so the restrictions of $C$
are nonsingular. The kernel dimension is $2r$ since $J$ times conjugation
squares to $-1$. In a transported basis the Pfaffian is $m^r p(m)$
with $p(0)>0$, by nonsingularity on the complement and the sign just fixed.

For site transformations $g$, the shifts intertwine with the real
block matrix $Q=\bigoplus_x I_4\otimes R(g_x)$.
Thus $M_m(U^g)=Q M_m(U)Q^T$ and $\det Q=1$. Transport every test row
by $Q^T$ on the right. Haar invariance, conjugation of plaquettes and
this determinant-one change of variables give covariance on the full
source polynomial. Parallel transport along an ordered path telescopes
at all interior vertices, so transported averages obey the same rule.

## 4. Ordered insertions including coincident points

For a list of rows $F_i(U)$ and odd externals $\eta_i$ anticommuting
with every field, form
\[
 P_m(F,\eta;U)=\int d\lambda\,
       e^{\lambda^T M_m\lambda/2+\sum_i\eta_i F_i\lambda}.
\]
Collect external variables to the left. For an increasing list of $k$
source labels, let $F_I$ have those rows in the given order. Its
coefficient is
\[
 (-1)^{k(k-1)/2}\sum_{|S|=k}\epsilon(S,S^c)
 \det (F_I)_{:,S}\ \mathrm{Pf}(M_m)_{S^c,S^c}.
\]
Here $\epsilon$ sorts the concatenation, an odd-dimensional Pfaffian
is zero, and the empty Pfaffian is one. Commuting the $k$ odd sources
to the left gives the initial sign. Antisymmetrizing the selected
coordinate columns gives the determinant and integrating the complement
gives the last factor. The ordered product of fields alone omits the
initial sign. This includes repeated positions, both chiralities,
arbitrary smooth gauge-dependent rows and bounded gauge multipliers.
Products of odd words use ordered concatenation before taking coefficients.
No inverse is used. A kernel basis as in §3 requires its full top wedge.
Choosing dual kernel rows gives a nonzero complementary Pfaffian, and
inserting all coordinates integrates to one even when the vacuum is zero.

For coordinate sources $\xi=F^T\eta$ the contact-subtracted convention
is $\widetilde P_m=e^{-\xi^T C^{-1}\xi/2}P_m$. Its inverse multiplies
by the opposite exponential. Each term of degree two pairs the specified
rows with $C^{-1}$ at the same site including the colour Kronecker delta.
Expansion gives every nested contact with exterior signs. The raw and
subtracted families thus contain exactly the same information. In the
free massive invertible case the raw generating exponential after division
is $\exp(\xi^T D_m^{-1}C^{-1}\xi/2)$ by completing the skew square,
which also fixes the covariance convention away from the contact.

## 5. Physical functional and removal of auxiliaries

For any bounded gauge test $L$, integrate $L G_\beta P_m$ against the
product Haar law and divide once by $Z_m=\int G_\beta\,\mathrm{Pf}M_m$.
Gauge-invariant words include all invariant contractions of parallel
transported spinors, curvature and Wilson lines, with adjoints, products
and finite differences. Keep open indices before taking singlets.
On the finite box each integral is finite by the bounds in §§1–4.
At identity $G_\beta>0$ and all AP momenta avoid zero. The massless
Pfaffian is strictly positive there by invertibility and continuation.
Continuity on a Haar-open neighbourhood and nonnegativity elsewhere
give $Z_0>0$. The massive case follows at once. This proof concerns the
physical background $B=0$. No division by a twisted partition is required.

There is no remaining heat, phase, Schur or auxiliary determinant in this
definition. If the sign series is used, each minor is a finite polynomial
in uniformly convergent bounded entries. Hence each fixed coefficient
converges uniformly for bounded rows and after Haar integration.
Convergence of the normalized coefficients follows from the strict
denominator bound at each fixed box. Counterterms at later blocking
steps must be compensated inside this same integral.

To define the candidate on $\mathbb R^4$ take equal sides $aN=\ell$
and compact physical tests. First send $a$ to zero at fixed $\ell$ on
the calibrated family, then grow $\ell$. AP spin gives ordinary trace
gluing in each time choice, with AP spin on the remaining axes. Periodic
supertrace gluing and finite-box supercharges are excluded. This specifies
the limits without asserting existence, reflection positivity or a
transfer Hamiltonian.

## 6. Haar derivatives

Let $\partial$ be an original-link derivative along $U_e\mapsto
e^{it t^a}U_e$, evaluated at zero. For a smooth test and a coefficient
$P$ of §4 the exact identity is
\[
 0=\int dU\,\left[(\partial L)G_\beta P+
 L\sum_{p\ni e}(\partial W_\beta(P_p))\prod_{q\ne p}W_\beta(P_q)P+
 LG_\beta\partial P\right].
\]
Here $\partial W_\beta$ differentiates the real trace with prefactor
$\beta/3$ and the second bump in the convolution, including the inverse
plaquette. On a reversed link $\partial U_e^*=-iU_e^*t^a$.
Differentiate each test row and replace the exponential by its product
with $\lambda^T C(1-m)(\partial D)\lambda/2$ for the action variation.
Section 2 justifies differentiation of the sign. The weighted coefficient
extends smoothly by zero because its closed support lies inside the
larger gap neighbourhood. Integration of its derivative vanishes by Haar
invariance on the whole group, including every collar term. Bounded
nonsmooth tests were used only for undifferentiated moments.
