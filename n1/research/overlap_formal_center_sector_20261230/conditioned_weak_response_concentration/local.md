# What weak response implies about the two color densities

Use KC = conditioned_kernel_curvature_concentration at
48d02c84725342207a30d78d77b8f49d644c28cc, README and probes
(P1)–(P9). We analyze the part **left after** (P9). The fields,
height, hard determinant, four AP shifts, all accidental zeros,
matched marginal and exact protected origin are unchanged.
The first estimates hold on every field, with any weights in
$[0,1]$. For the simultaneous bound with the part in (P9)
choose its eligible weights and keep the hypotheses for that choice.

At a fixed protected field $Y$, root $z$ and sweep parameter $x$,
write $P=P_0^+$ for the full majority kernel projection,
$\chi$ for its chirality sign and
$$
 V=(S_x-J_{zx})^{1/2},\qquad R=\lfloor\beta\rfloor.
$$
Here $V$ is a contraction, with range in the minority soft space
and $\|DV\|\le t$. Its columns need not form a spectral basis.
Use complex traces. At site $w$ define real positive semidefinite
three-by-three color matrices
$$
 P_w=\operatorname{tr}_{\rm spin}(PP^\dagger)(w,w),\qquad
 Q_w=\operatorname{tr}_{\rm spin}(VV^\dagger)(w,w),
 \qquad p_w=\operatorname{tr}P_w,\quad q_w=\operatorname{tr}Q_w .
$$
Reality follows from the quaternionic symmetry acting by spin
conjugation and ordinary complex conjugation on real color frames.
Both $p_w,q_w$ are at most six, $\tau_Y(z)=p_z/\operatorname{Tr}P$
and $q_w/2$ is exactly the remaining positive derivative at $w$.
Where $p_w q_w>0$ write
$$
 d_w=1-\frac{\operatorname{tr}(P_wQ_w)}{p_wq_w}\in[0,1],
$$
and put $d_w=0$ otherwise.

We prove a small bound on a weighted positive portion of this
remaining derivative at **occupied, color-misaligned sites**.
The weights use the local error in the signed first variation.
They do not use a nonzero derivative as a hypothesis. A second
estimate bounds the error with second covariant differences.
The obstruction is that $p_z$ need not imply sizable $p_w$
or sufficient regularity throughout the ball.

## 1. The first variation with its two Wilson legs

Use $H=\Gamma H_0$ for the mass-one Hermitian kernel,
$S=|H|$ in the following operator calculations only,
$Q=\operatorname{sign}H$, $D=(1+\Gamma Q)/2$.
Take columns $u$ of $P$ and $v$ of $V$. Then
$Qu=-\chi u$, $\Gamma v=-\chi v$ and
$v_\chi=(1+\chi Q)v/2=v+\chi\Gamma Dv$. For any link tangent,
$$
 \langle u,\partial D\,v\rangle
    =\chi\int_0^\infty
       \langle e^{-sS}u,(\partial H)e^{-sS}v_\chi\rangle\,ds .       \tag{C1}
$$
Indeed on opposite signs the divided difference of the sign function
is $2/(|\lambda|+|\lambda'|)$, and on equal signs it is zero.
This follows by differentiating the two spectral contour integrals,
also for repeated eigenvalues since each branch is constant.
Use the Wilson gap of A/gauge_weight §1 and F/anchors for the
original corrected support. Equation (C1) differentiates the
operator while freezing the columns.

At $w$ and in direction $\mu$, take an outgoing variation by
left multiplication and an incoming one by right multiplication,
so both Lie generators are expressed in the frame at $w$.
Use $A_i=\operatorname{ad}_{i\sigma_i/2}$ for the three axes,
with $\sigma_i$ Pauli matrices and the prefactor the imaginary unit.
Any common change to equivalent fixed Lie normalization costs
only a numerical constant in the estimates. Passing between
right and left frames is orthogonal. Write $T_\mu$ for the
actual signed covariant shift and $L_\mu=1-(T_\mu+T_\mu^*)/2$.
Replacing $e^{-sS}$ by $e^{-s}$ and $v_\chi$ by $v$ in (C1)
gives $\langle u,\partial H_0 v\rangle/2$. For the outgoing
link this is
$$
 \tfrac14\big[\langle u(w),\gamma_\mu A_i(T_\mu v)(w)\rangle+
             \langle (T_\mu u)(w),\gamma_\mu A_i v(w)\rangle\big].
$$
Indeed in $H_0$ the forward and backward coefficients are
$-(1-\gamma_\mu)/2$ and $-(1+\gamma_\mu)/2$.
The adjoint hop differentiates with the opposite sign and
the scalar spin terms vanish between opposite chiralities.
The incoming formula uses $T_\mu^*$ in both places.
**Average** the two readings. The resulting leading part is
$$
 \begin{split}
 I_{\mu i}(u,v)&=\tfrac12\langle u(w),\gamma_\mu A_i v(w)\rangle,\\
 \text{plus }&-\tfrac14\big[
 \langle (L_\mu u)(w),\gamma_\mu A_i v(w)\rangle+
 \langle u(w),\gamma_\mu A_i(L_\mu v)(w)\rangle\big].
 \end{split}                                                       \tag{C2}
$$
Thus no first spatial difference is needed in the error.

For $X=P,V$ denote by $m_X(w)$ respectively $p_w,q_w$, and use
$\mathbf1_y$ for site projection. Put
$$
 \begin{aligned}
 b_X(w)&=\sum_y e^{-c\,{\rm dist}(w,y)}m_X(y),\\
 e_X(w)&=\sum_y e^{-c\,{\rm dist}(w,y)}
     \sum_{T\in\{S-I,D,L_1,L_2,L_3,L_4\}}\|\mathbf1_y T X\|_{HS}^2,\\
 E_w&=b_P(w)e_V(w)+b_V(w)e_P(w).
 \end{aligned}
$$
Here $c>0$ is sufficiently small and fixed. The sum over
$\mu,i$ and all column pairs of the squared error of the **actual**
averaged readings from $I_{\mu i}$ is at most $C E_w$.

To check this, the contour argument of KC/local §2 gives site
block bounds $C e^{-c_1 s-c_2{\rm dist}(a,b)}$ for $e^{-sS}$.
Use $e^{-s\zeta}$ on the positive contour and $e^{s\zeta}$ on the
negative one. The same argument gives exponential locality for
$D,S$. At either endpoint the Hilbert–Schmidt norm of the rows
of $e^{-sS}X$ is therefore at most $Ce^{-c_1s}\sqrt{b_X(w)}$.
By
$$
 e^{-sS}-e^{-s}I=-\int_0^s e^{-(s-u)S} e^{-u}(S-I)\,du
$$
the corresponding difference costs
$Ce^{-c_3s}\sqrt{e_X(w)}$ with smaller $c_3>0$.
The extra $\chi\Gamma DV$ term also costs
$Ce^{-c_1s}\sqrt{e_V(w)}$. Since $e_X\le C b_X$ by locality,
expanding the product difference in (C1), using the two endpoint
blocks of $\partial H$, and integrating the Hilbert–Schmidt
triangle inequality gives the asserted estimate. The explicit
second differences in (C2) obey it directly.

## 2. Color alignment and the weak part of the actual score

Summing over all directions, color axes and columns gives
$$
 \sum_{\mu,i,u,v}|I_{\mu i}(u,v)|^2
    =\tfrac12(p_w q_w-\operatorname{tr}P_w Q_w).                   \tag{C3}
$$
Indeed the four opposite-chirality Clifford blocks divided by
$\sqrt2$ are an orthonormal basis of the complex two-by-two
matrices for the Hilbert–Schmidt product. The diagonal norms and
off-diagonal orthogonality follow by the Clifford relations and
the vanishing trace of $\gamma_\mu\gamma_\nu$ on a fixed Weyl
space for $\mu\ne\nu$ (conjugate by a product of two gammas
sharing exactly one axis). Contracting the spin indices thus
gives $\tfrac12\sum_i\operatorname{tr}P_w A_i Q_w A_i^*$.
The three real adjoint axes are cross products up to sign, so
$\sum_i A_i Q_w A_i^*=q_w I-Q_w^T$. This proves (C3) for
arbitrarily color-entangled spinors. If $p_w q_w>0$ and
$d_w\le d$, each normalized color matrix has top eigenvalue at
least $1-d$. For a top unit eigenvector $n$ of $P_w$,
$n^T Q_w n/q_w\ge1-2d$, by bounding the trace of the remaining
part of $P_w/p_w$ by $d$. Hence the exceptional alignment is
near a **common real color line**.

Use interior sites $w\in B_{R-1}(z)$ and let $a_w$ be the minimum
of the eight incident KC link weights. Set $a_w=0$ elsewhere.
Enlarging the tested link ball by one, as allowed in KC, also
treats its boundary. For each link $e$ and generator consider
$B=P(\partial_e D)V$. Its weighted norm satisfies
$\|a_{z,e}B\|^2\le N^{-1/5}$ by the functional calculus of
$H_{zx}$ in KC (P9). Indeed $V H_{zx} V\le N^{-1/5}I$.
Moreover
$$
 a_{z,e}^2\|B\|_{HS}^2\le C(1+\log N)^4 N^{-1/5}.                  \tag{C4}
$$
The derivative is a contour integral of two exponentially
localized resolvents with the finite-rank insertion $\partial_e H$.
Cutting its output to distance $C_0\log N$ from the link costs
$O(N^{-10})$ in Hilbert–Schmidt norm for large $C_0$, by summing
squared blocks. The cut derivative composed on the left and
right with $P,V$ has rank $O((1+\log N)^4)$ and operator norm
at most the original compressed norm plus this error.
This argument does not multiply the small operator norm by
the full number of soft modes.

For a fixed sufficiently large numerical $C_*$ define
$$
 g_w=\begin{cases}
 \big[d_w-C_* E_w/(p_w q_w)\big]_+&p_w q_w>0,\\
 0&\text{otherwise}.
 \end{cases}
$$
Then uniformly on every field and root, including any extra kernels,
$$
 \sum_{w\in B_R(z)} a_w^2 p_w q_w g_w\le N^{-1/5+o(1)} .           \tag{C5}
$$
Indeed combine (C2)–(C4) with the squared triangle inequality,
charging each link twice at most. The power of $\log N$ costs
$N^{o(1)}$ even after the $O(\beta^4)$ site sum.
For any fixed $0<\sigma<1/5$ put
$\omega_w=\min(1,N^\sigma a_w^2 p_w g_w)$. Consequently
$$
 E_m\sum_z\tau_Y(z)\int_0^1
          \sum_{w\in B_R(z)}\tfrac12 q_w\omega_w\,dx
          \le N^{-1/5+\sigma+o(1)}.                               \tag{C6}
$$
This is a positive part of the **remaining** derivative, with the
exact original normalization. It controls the full remainder at
sites where $a_w^2 p_w g_w\ge N^{-\sigma}$, even on arbitrary
joint subevents. The errors in $g_w$ use spatial rows of actual
operators. There is no assertion that these sites exhaust the
local score.

## 3. A second-difference estimate with a local curvature cost

We give a bound on $e_X$ which preserves one extra power of
the plaquette chord in the squared error. Let $l\ge1$ be integral.
Let $\delta$ bound the maximum adjoint plaquette chord on faces
with a vertex in $B_{6l+10}(y)$, and $L=\sum_i L_i$. For $f$
supported on $B_{3l}(y)$,
$$
 \sum_i\|L_i f\|+\|(S-I)f\|
       \le C\big(\|Df\|+(\delta+e^{-c l})\|f\|\big).               \tag{C7}
$$
This goes beyond using the first kinetic form
$\langle f,Lf\rangle\le14\|Df\|^2+C\delta\|f\|^2$.
There is no assumption on the exterior beyond the original collar.

Put $d_i=1-T_i$. Write $S'=|H_0^*|$.
By A/plaquette_low_mode_count (2)–(3), for either $Z=S,S'$,
$$
 Z^2-I=K+E,\quad K=\tfrac12\sum_{i<j}(d_jd_i)^* d_jd_i,\qquad
 L+(S+S')/2-I=2DSD^\dagger .                                     \tag{C8}
$$
Here $E$ is a fixed sum of commutators of signed shifts with
bounded short factors, possibly different for the two choices.
In particular its norm on vectors supported on $B_{5l+4}$ is
at most $C\delta$. For $S'$ conjugate by $\Gamma$.
The same local bound holds for commutators $[d_j d_i,L]$,
$[L,Z^2]$ and $[d_j,d_i^*],[d_j,d_i]$ for distinct axes,
by the product rule and the elementary face differences.

Take $F=(Z+I)^{-1/2}$. Both $F$ and the contour resolvents for
$Z^2$ have exponentially decaying blocks by the argument in §1,
now with range two and spectral interval $[1/2,169]$.
Use a contour for $(1+\sqrt{\zeta})^{-1/2}$ in the right
half-plane. Commuting $L$ through it gives
$$
 \|[L,F]f\|\le C\alpha\|f\|,\qquad
 \alpha=\delta+e^{-c l}.
$$
Indeed the middle factor is $[L,Z^2]$ and the right resolvent
has exponentially small norm from $B_{3l}$ to the exterior of
$B_{4l}$. The same locality argument gives
$\|E Ff\|+\|[d_jd_i,L]Ff\|\le C\alpha\|f\|$.

For $g=f$ or $g=Ff$ we have
$$
 \sum_{i,j}\|d_jd_i g\|^2\le C(\|L g\|^2+\alpha^2\|f\|^2).          \tag{C9}
$$
To verify, expand $4\|L g\|^2$ in the terms
$\langle d_i^*d_i g,d_j^*d_j g\rangle$. Commuting $d_j$
through $d_i^*d_i$ gives the main term
$\|d_i d_j g\|^2$ and errors
$$
 \langle[d_j,d_i]g,d_i d_j g\rangle
   +\langle[d_j,d_i^*]d_i g,d_j g\rangle .
$$
The first costs $C\alpha\|f\|\|d_i d_j g\|$. The second costs
$C\delta\|d_i g\|\|d_j g\|+C e^{-c' l}\|f\|^2$ by truncating
$d_i g$ to $B_{5l}$. Decrease $c$ to absorb this exponential
in $\alpha^2$. Use $\sum\|d_i g\|^2=2\langle g,Lg\rangle$
and Young's inequality, absorbing half the main sum. This
proves (C9). In particular
$\|L_i f\|=\|d_i^2 f\|/2$, by unitarity.

Now $Z-I=F(K+E)F$. Write $g=F f$, so
$\|L g\|\le C(\|L f\|+\alpha\|f\|)$.
By (C9), both $\|K g\|$ and $\|(Z-I)f\|$ have this bound.
Also
$$
 \Re\langle L f,(Z-I)f\rangle
     \ge -C\alpha\|f\|(\|L f\|+\alpha\|f\|).                      \tag{C10}
$$
Indeed the $E$ term costs $C\alpha\|f\|\|L f\|$.
In $\langle F Lf,K g\rangle$ commute $F$ past $L$ at the
claimed cost. In $\langle Lg,K g\rangle$ commute $L$ past
each $d_jd_i$ at cost $C\alpha\|f\|\|d_jd_i g\|$.
The main terms $\langle L d_jd_i g,d_jd_i g\rangle$ are
nonnegative. Pair (C8) with $Lf$ and take real parts.
Apply (C10) to both $Z$, use $\|D^* f\|=\|Df\|$ and the
bounded operator norms. Absorb the linear errors to get
$\|L f\|\le C(\|Df\|+\alpha\|f\|)$. The preceding estimates
give (C7).

## 4. A spatially aggregated test

For $X=P,V$ use $m_X$ of §1, writing $M_X(B)=\sum_{w\in B}m_X(w)$,
and $u_P=0,u_V=t$. With $\delta,l,y$ as in §3,
$$
 \sum_{w\in B_l(y)} e_X(w)
 \le C\big[(\delta+l^{-1})^2 M_X(B_{4l}(y))
                +l^4(u_X^2+e^{-c l})\big].                        \tag{C11}
$$
Take a cutoff one on $B_{5l/2}$, vanishing outside $B_{3l}$,
with Lipschitz constant $C/l$. Apply (C7) columnwise to
$\phi X$. In $D\phi X$ the term $\phi DX$ has Hilbert–Schmidt
norm at most $C l^2 u_X$ by the output rank.
For $[D,\phi]X$ use norm $C/l$ on $B_{4l}$ by row and column
sums and exponential decay on the complement. More explicitly
the outside-input commutator is $-\phi D\mathbf1_{B_{4l}^c}$
of rank $O(l^4)$ and exponentially small operator norm.
On $B_{2l}$ replacing $\phi X$ by $X$ in the output rows of
the operators in $e_X$ costs $C l^2 e^{-c l}$ in Hilbert–Schmidt
norm by the same argument. The remaining smoothed tails for
$w\in B_l$ cost $C l^4 e^{-c' l}$ after summing, since each
site row has bounded squared norm. This proves (C11).

As a consequence let $l=R$, $y=z$,
$\alpha_z=\delta+1/R$, and for $0<\sigma<1/5$ set
$$
 h_w=\min\left(1,N^\sigma a_w^2 p_w,\frac{p_w}{b_P(w)},
                         \frac{\alpha_z^2 p_w}{e_P(w)}\right)
$$
with $h_w=0$ at $p_w=0$ and the last fraction infinite for
zero denominator otherwise. Then on each actual field and root,
$$
 \sum_{w\in B_R(z)}h_w q_w d_w
 \le C\alpha_z^2 M_V(B_{4R}(z))
     + C R^4(t^2+e^{-cR}) + N^{-1/5+\sigma+o(1)} .                 \tag{C12}
$$
Indeed for the part $g_w$ use (C5). The cost from subtracting
the error in $g_w$ is at most
$C\sum_{B_R}(e_V+\alpha_z^2 b_V)$ by the two other fractions.
Apply (C11) and sum the exponential kernel in $b_V$.
This version uses only the majority regularity in its weight.
For instance the sites with $h_w,d_w$ both bounded below by
fixed positive constants contribute $O(1)$ on roots and sweep
parameters with $\alpha_z^2 M_V(B_{4R})=O(1)$.
If $\delta=O(\beta^{-1/2})$ this allows $O(\beta)$
minority mass in the larger ball. More generally one can integrate
(C12) against the actual $E_m\sum_z\tau_Y(z)\int_0^1 dx$,
also after joint restrictions. The right side then uses the
**joint** weighted mean of $\alpha_z^2 M_V(B_{4R})$.

Neither that mean nor a positive lower bound on the tested
fractions is established in general. In particular small slack,
near absence of majority density at the minority location, a
common real color line, or a large local error can all defeat
the detection. No argument here turns weak response into small
total minority mass without controlling these alternatives.
