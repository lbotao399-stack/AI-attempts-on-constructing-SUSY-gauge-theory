# Screening a coherent comparison by a single majority line

Use WR = conditioned_weak_response_concentration at
b70d138cc8388abcc1c2ef87309e2c3b9f4bdf36, especially
WR/README, WR/coarse (S8) and WR/local (C1)–(C3),(C7).
This is a test on $K_0$ itself. It gives exponential attenuation
from two different sets of sites in the marked ball. The second
set can have holes of any fixed covering radius, at the price
of a smaller allowed curvature. No distributional estimate on
the holes or the line is claimed.

## 1. Law, line and statement

Keep WR's original matched first-node $E_m$, including the
clipped one-Majorana factors on both index events, all their
extra kernels, the four AP signs, fixed restrictions, link
weights, and exact majority origin distribution $\tau_Y$.
Use the exclusions for the joint test in WR/README. On a
retained $(Y,z)$ use the chosen exact maximizing unit vector
$u$ and scales $\mathcal J$ of WR/coarse §Coherent comparison,
with $n_s=\|\zeta_s u\|\in[N^{-1/20},1]$. Write
$H=\Gamma H_0$, $S=|H|$, $Q=\operatorname{sign}H$,
$D=(I+\Gamma Q)/2$, $\Gamma u=\chi u$, $M=(I-\chi\Gamma)/2$,
and use the original corrected collar. Put
$$
 \mathcal U=[u,Ju],\qquad
 L_\mu=1-(T_\mu+T_\mu^\dagger)/2,\quad
 b_\mu=(T_\mu-T_\mu^\dagger)/2,\quad L=\sum_\mu L_\mu ,
$$
where $J$ here is spin charge conjugation and $T_\mu$ is
the adjoint signed shift. Let $a_w$ be the minimum link weight on
the eight incident links, used on $B_{R-1}(z)$ only. At $w$,
let $\lambda_1\ge\lambda_2\ge\lambda_3$ be the eigenvalues
of the **real** Gram matrix of the three Weyl spinors
$u_j(w)$, with entries $\Re\langle u_j,u_k\rangle$. Use
$$
 d_3=(\lambda_2\lambda_3/\lambda_1)^{1/2},\qquad
 d_2=(\lambda_2+\lambda_3)^{1/2},
$$
both zero at zero trace. For a vector $f$ let $b[f],e[f]$
be WR/local §1's $b_X,e_X$ applied to the column $f$,
using one sufficiently small fixed exponential rate $c_0$.
In particular $b[f](w)=\sum_y e^{-c_0 d(w,y)}|f(y)|^2$,
and $e[f]$ sums $b[Af]$ for $A=S-I,D,L_1,\ldots,L_4$.
Here $d$ is graph distance.

Fix $0<\theta<1/20$, a finite constant $B_*>0$ and integer
$k\ge0$. At each scale define sets $G_{j,s}$ of anchors in
$B_{R-1}(z)$ by $a_w d_j(w)\ge n_s N^{-\theta}$ and
the respective additional test
$$
 \begin{array}{ll}
 j=3:&
 \sqrt{b[(S-I)u](w)}+
   \sum_\mu(|L_\mu u(w)|+|b_\mu u(w)|)\le\epsilon d_3(w),\\
 j=2:& b[u](w)\le B_* d_2(w)^2,\qquad
             e[u](w)\le\epsilon^2 d_2(w)^2 .
 \end{array}                                                       \tag{L1}
$$
Use $\epsilon>0$ sufficiently small in terms of $k,B_*$ and
fixed operator constants. Define
$$
 \begin{aligned}
 \Omega_{3,s}&=G_{3,s},\\
 \Omega_{2,s}&=\{w\in B_R(z):d(w,G_{2,s})\le k,\quad
   \text{all incident adjoint plaquette chords at }w\le\epsilon\},\\
 D_s(w)'&=\max_{j=2,3} d(w,\Omega_{j,s}^c),\qquad
 p_s(w)=N^{-1/10+2\theta}+\exp(-c D_s(w)').
 \end{aligned}                                                     \tag{L2}
$$
Empty anchor sets have infinite distance. The prime distinguishes
this depth from the polynomial overlap $D_s$. For some fixed
$c>0$, writing $H_0^{\rm cut}=K_0\mathbf1_{(R^{-4},1]}(K_0)$,
$$
 \operatorname{tr}\mathbf1_w H_0^{\rm cut}
 \le\operatorname{tr}\mathbf1_w K_0
 \le C F_0(w)
      \left(\frac1{|\mathcal J|}\sum_{s\in\mathcal J}
                         p_s(w)^{-1}\right)^{-1}.                 \tag{L3}
$$
Traces can use WR's complex or quaternion units at a constant
factor. In particular on sites with **even one** scale at depth
$\ge A\log\beta$, the entire marked trace after
$E_m\sum_z\tau_Y(z)\int_0^1dx$ is $O(\beta^{-D_*})$
for any fixed $D_*>0$ and sufficiently large fixed $A$.
Indeed $|\mathcal J|=O(\beta)$ and $|B_R|=O(\beta^4)$.
For a sufficient test on all sites one can integrate the
right side of (L3) and ask for $O(1)$, or keep a different
upper bound on the complement. There is no substitution of
an unconditioned expectation here. The anchor tests require
no minority eigenfunctions, with the original $F_0$ still
used as a multiplier.

## 2. Recovering a site from the mixed Wilson response

Fix $s$ and $v=A_s^{-1/2}f$ for a unit input on WR's
opposite space $\mathcal D_s$, extended by zero. By the
definition of $A_s$,
$$
 \|v\|\le1,\qquad \|Dv\|\le C/s,\qquad
 \sum_{e,i}a_{z,e}^2
   \|\mathcal U^\dagger(\partial_{ei}D)v\|^2
                   \le C n_s^2 N^{-1/10}.                          \tag{L4}
$$
Indeed the derivative paths for $D_s$ through any tested link
stay inside $B_s(z)$ where $\zeta_s=1$. The full line
matrix element of $\partial D_s$ equals $n_s$ times the
one on the normalized cut line. WR/coarse's uniform exponential
series tail for the operator and each derivative absorbs all
$O(R^4)$ terms. Right or left differentiation in a common
endpoint frame costs at most a fixed constant.

For the $j=3$ test use a single Wilson resolvent leg
$$
 v_\chi=(I+\chi Q)v/2=v+\chi\Gamma Dv,\quad
 g=(S+I)^{-1}v_\chi,\quad g_-=Mg,\quad g_+=(I-M)g .
$$
Write $\mathcal V(w)=\sum_y e^{-c_0 d(w,y)}|v(y)|$.
In (C1) replace **only** $e^{-tS}\mathcal U$ by
$e^{-t}\mathcal U$, with $t$ here an integration parameter.
This gives $\mathcal U^\dagger(\partial H_0)g$ up to
$C\sqrt{b[(S-I)u](w)}\mathcal V(w)$ for an incident link.
Indeed Duhamel's formula from WR/local §1 bounds the changed
leg at either endpoint by $Ce^{-c't}\sqrt{b[(S-I)u](w)}$.
The other leg costs $Ce^{-c't}\mathcal V(w)$ there by the
same contour bounds, since $Q$ is exponentially localized.
The chirality on the left cancels both signs.

For the real skew adjoint generator $A_i$ at $w$, the outgoing
and incoming leading terms respectively are, evaluating all
rows at $w$,
$$
 \begin{aligned}
 &\tfrac12[\mathcal U^\dagger A_i(-T_\mu g_+
       +\gamma_\mu T_\mu g_-)
   +(T_\mu\mathcal U)^\dagger A_i(g_++\gamma_\mu g_-)],\\
 &\tfrac12[(T_\mu^\dagger\mathcal U)^\dagger A_i
                      (-g_++\gamma_\mu g_-)
   +\mathcal U^\dagger A_i(T_\mu^\dagger g_+
                         +\gamma_\mu T_\mu^\dagger g_-)] .
 \end{aligned}
$$
These follow from the two hop coefficients of
$H_0=L-1+\sum\gamma_\mu b_\mu$, with the opposite sign
from differentiating the inverse hop. Their **sum** is
$$
 \mathcal U^\dagger A_i Y_\mu
 +(b_\mu\mathcal U)^\dagger A_i g_+
 -(L_\mu\mathcal U)^\dagger A_i\gamma_\mu g_- ,
 \qquad Y_\mu=-b_\mu g_++\gamma_\mu(2-L_\mu)g_- .                    \tag{L5}
$$

On a majority spin-color row $y$, the map
$y\mapsto(\mathcal U(w)^\dagger A_i y)_i$ has minimum singular
value at least $c d_3(w)$. To see it, rotate real colors to
diagonal Gram and write $U_j=[u_j,Ju_j]$ in a quaternion
frame. The readings are, up to signs and orthogonal rotation,
$r_{ab}=U_a^\dagger y_b-U_b^\dagger y_a$ for $a<b$.
If $\lambda_3>0$, solve
$y_b=U_1(U_b^\dagger y_1+r_{1b})/\lambda_1$ for $b=2,3$.
In $r_{23}$ the coefficient of $y_1$ is
$$
 (U_2^\dagger U_1U_3^\dagger-U_3^\dagger U_1U_2^\dagger)/\lambda_1 .
$$
It is $2d_3$ times a unitary. In a common left frame with
$U_1=\sqrt{\lambda_1}I$, the other two matrices are orthogonal
imaginary quaternions, hence anticommute. The coefficients
of $r_{1b}$ have norms at most one. Substitution proves the
bound. This individual row inversion fails at rank two.

Now $(H_0+\chi\Gamma)g=\chi\Gamma v_\chi$ by functional
calculus, so
$\sum\gamma_\mu b_\mu g_++(L-2)g_-=-Mv_\chi$.
Contracting (L5) gives
$$
 \sum_\mu\gamma_\mu Y_\mu=Mv_\chi+6g_-
       =\mathcal T v+O_{\ell^2}(1/s),
 \qquad \mathcal T=I+6 M(S+I)^{-1}M\quad\text{on }M.               \tag{L6}
$$
This coefficient is six in four dimensions with the mass-one
Wilson kernel. Both $\mathcal T$ and its inverse have uniform
exponential decay. Indeed $\mathcal T\ge I$ and conjugation
by $e^{\eta d(x,\cdot)}$ perturbs it by $O(\eta)$ in operator
norm by row and column sums. Inverting after conjugation at
small fixed $\eta$ gives the inverse claim.

Use (L1), (L4)–(L6) and $|g(w)|\le C\mathcal V(w)$ to get
$$
 |(\mathcal T v)(w)|\le C\big[N^{-1/20+\theta}
                          +\epsilon\mathcal V(w)\big]
                  \quad(w\in\Omega_{3,s}).
$$
Outside, use the constant norm bound. For
$h(w)=N^{-1/20+\theta}+\exp[-c' d(w,\Omega_{3,s}^c)]$,
both convolutions, by the absolute blocks of $\mathcal T^{-1}$
and by the exponential in $\mathcal V$, have bounded norm on
$\sup_w|v(w)|/h(w)$, since $h(y)/h(w)\le e^{c'd(y,w)}$
for small fixed $c'$. Absorb the $\epsilon$ term to obtain
$|v(w)|\le C h(w)$ everywhere. This proof requires no
extra small chord test.

## 3. Allowing rank two and missing anchors

For $w\in G_{2,s}$ the two-column version of WR/local
(C1)–(C3) gives
$$
 |v(w)|^2\le C\left[N^{-1/10+2\theta}
                 +\epsilon^2 b[v](w)+B_* e[v](w)\right].          \tag{L7}
$$
Indeed use $\mathcal U$ and $[v,Jv]$, which need no
spectral-subspace condition in the error estimate of (C2).
The actual readings for both columns obey (L4) by Kramers
symmetry. In (C3) the real color matrix on the left is
twice the site Gram, so its trace minus its largest eigenvalue
is $2d_2^2$. This bounds the leading square from below by a
constant times $d_2^2|v(w)|^2$. Divide the error bound and
the controlled readings by $d_2^2$ to get (L7).

Fix any $w_0\in\Omega_{2,s}$ and write
$d_*=d(w_0,\Omega_{2,s}^c)$,
$W(w)=e^{-\eta d(w,w_0)}$ with $0<\eta<c_0/4$ to be chosen,
$f_1=Wv$. For $l=\lfloor d_*/20\rfloor$ sufficiently large
we have
$$
 \begin{aligned}
 \sum_{A=S-I,D,L_1,\ldots,L_4}\|Af_1\|
 &\le C[(\eta+\epsilon)\|f_1\|+s^{-1}+e^{-c_\eta d_*}],\\
 \sum_w W(w)^2 e[v](w)
 &\le C[(\eta+\epsilon)^2\|f_1\|^2+s^{-2}+e^{-c_\eta d_*}],\\
 \sum_\mu\|(I-T_\mu)f_1\|^2
 &\le C[(\eta+\epsilon)\|f_1\|^2+s^{-1}+e^{-c_\eta d_*}].         \tag{L8}
 \end{aligned}
$$
Constants multiplying the small parameters are independent
of $\eta,\epsilon$ for all sufficiently small $\eta$.
Indeed $\|[A,W]v\|\le C\eta\|f_1\|$ by row and column sums
using the exponential ratio bound. Thus
$\|Df_1\|\le C(s^{-1}+\eta\|f_1\|)$. Apply WR/local (C7)
to $\mathbf1_{B_{3l}(w_0)} f_1$, paying at most
$C e^{-3\eta l}$ in all unweighted norms by $\|v\|\le1$.
The required faces through $B_{6l+10}$ satisfy (L2).
This proves the first line. Moving $W$ through the smoothed
squares by $W(w)^2/W(y)^2\le e^{2\eta d(w,y)}$ costs a fixed
factor. Apply the same commutator estimate and the first
line for the second. The last line follows from
$2\langle f_1,L f_1\rangle$.

Each site in $\Omega_{2,s}$ is joined to an anchor by at
most $k$ edges. Telescoping along the signed unitary shifts,
squaring and summing gives
$$
 \|f_1\|^2\le C_k\left[\sum_{G_{2,s}}|f_1(w)|^2+
                \sum_\mu\|(I-T_\mu)f_1\|^2\right]
                  + e^{-2\eta d_*}.
$$
Indeed each path endpoint or edge can serve at most a constant
times $(1+k)^4$ starting sites using shortest paths, and the
last term covers the exterior. Sum (L7) against $W^2$ on
the anchors, using $\sum W^2\le C_\eta$ and
$\sum W^2 b[v]\le C\|f_1\|^2$, and insert (L8). Choose
$\eta,\epsilon$ sufficiently small for the fixed $k,B_*$
and absorb the resulting multiple of $\|f_1\|^2$. This gives
$$
 |v(w_0)|^2\le C_{k,B_*}(N^{-1/10+2\theta}+e^{-c_\eta d_*}),
$$
also for bounded depths or sites outside by enlarging the
constant. Thus either argument bounds a site evaluation of
$A_s^{-1/2}$ in squared operator norm by $C p_s(w)$.

For completeness, for any $y$ on the common core,
$\langle y,K_s^{-1}y\rangle$ is the least $A_s$ energy
of a vector with $C_R v=y$. This follows by substituting
$v=A_s^{-1}C_R^\dagger K_s^{-1}y$ and taking the orthogonal
remainder in the energy inner product. Therefore
$\langle y,K_s^{-1}y\rangle\ge |y(w)|^2/(C p_s(w))$.
Average, take $y=K^{1/2}f$ for any unit core vector, and
use the bounded site rank to pass from operator norm to
trace. Multiplication by $F_0$ gives (L3) without commuting
site projections through a spectral cut.

The fixed-$k$ test does not allow sparse anchors with diverging
covering radius at a fixed curvature tolerance. Very small
line density, common real color alignment, tiny link weights,
missing chord control in the second test and sites close to the
boundary may leave the bound of constant order **per site**.
In particular the weighted size of these residual sets is open.
No scalar estimate here implies physical source normalization
or a statement about the volume limit.
