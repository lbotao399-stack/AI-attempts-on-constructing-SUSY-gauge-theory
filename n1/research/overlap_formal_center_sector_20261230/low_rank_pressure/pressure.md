# A determinant quotient for the original sector pressures

All assumptions, source aliases and conventions are in [README](README.md).
Write $S=N^3$, $V=N^4$, $\ell=1+\log\beta$,
$R$ for the largest power of three through $\delta\beta/\ell^2$
and $s_*$ for the reciprocal of the largest power of two through
$\beta^{19/25}$. Put
$$
 u=1/(8R),\qquad b=s_*/4,\qquad M=V\beta^{-3-1/100000}.
$$
Eventually $\beta^{-1}\le u<b$. We use $\delta>0$ fixed as in
A/overlap_folded_transport_dec24 §1, first picking the rectangle
constant and then taking $\delta$ sufficiently small for the doubled
constant. Write $C_m(t)$ for the square root of the full product of
singular values of $D_m$ floored at $t$. It counts every skew pair
once. Unmarked target operators have four AP cuts. A subscript
$\mathrm T$ marks the auxiliary untwisted operator with temporal AP
and periodic space.

## 1. Claim and thermal input

Let $p_m^\natural$ be the product after skipping the first $h$
skew slots of $D_m$, so $p_0^\natural=c_h$ and
$p_m^\natural=m^{-h}p(m)$ at $m>0$. For the actual
$Z^\natural_{B,m}=\int p_m^\natural d\mu_B$, define the comparison
integral
$$
 \mathcal M_m=\int e^{F_m}\,d\mu_0,\qquad
 F_m=\operatorname{Tr} f_{s_*}(|D_{m,\mathrm T}|),\qquad
 f_y(v)=\frac14\left[\log(v^2+y^2)-q-q^2/2\right],\quad
 q=\frac{y^2}{v^2+y^2}.
$$
The trace has $12V$ entries. Uniformly in all 64 labels and
$0\le m\le1$, for sufficiently large cutoffs we obtain
$$
 e^{-o(M)}\mathcal M_m
 \ \le\ \max(m,b)^h Z^\natural_{B,m}
 \ \le\ \int C_m(b)\,d\mu_B
 \ \le\ e^{o(M)}\mathcal M_m .                                    \tag{P1}
$$
Every $o(M)$ in a cost denotes a nonnegative bound independent of
the label and mass. In particular
$$
 0\le \log\frac{\int C_0(b)\,d\mu_B}{b^h z_h}\le M,\qquad
 \left|\log\frac{Z^\natural_{B,m}}{Z^\natural_{0,m}}\right|\le M      \tag{P2}
$$
eventually, since $\log(1/b)=O(\ell)$. Here $0$ in the subscript
of $Z$ means zero flux. The pressure difference can still grow
without bound. The estimate improves the zero-mass lower comparison
of F/pressure (3), in particular for labels lacking a spectator axis.
It preserves the sharper one-sided and restricted-domain estimates of F/sheet on their
own domains. No second-moment improvement to F/pressure (3) is used.

Let $\mathcal G$ be the single untwisted event in
A/overlap_path_frames_dec20 §§1–3 with this doubled constant.
The [depth estimate](depth.md) gives
$$
      \int_{\mathcal G} e^{F_m}\,d\mu_0
                    \ge e^{-o(M)}\mathcal M_m.                       \tag{P3}
$$
The proof below is modular. Using A/overlap_folded_vacuum_dec24 (4)
and A/overlap_current_flow_sea_dec24 §2 unchanged gives the entire
argument with $M$ replaced by $M_0=V\beta^{-3-2/10^8}$.

On every field $e^{F_m}\ge C_{m,\mathrm T}(b)$, since
$f_{s_*}(v)\ge\frac12\log v$ by its nonnegative height derivative,
and $f_{s_*}(v)\ge\frac12\log s_*-3/8$ by its nonnegative
$v^2$ derivative. On $\mathcal G$ the reverse comparison is
$$
 F_m\le\log C_{m,\mathrm T}(u)+CV\ell s_*^4.                         \tag{P4}
$$
Indeed the number of complex slots through $v$ is at most
$CV(v+1/R)^4$ by A/overlap_path_form_dec20 (5) and
$|D_m|^2=m^2+(1-m^2)|D|^2$. Below $s_*$ the loss per slot
is at most $\log(2s_*^2/u^2)/4$. Above $s_*$ integrate the
derivative $y\partial_y f_y=q^3/2$ from zero to bound the
loss by $(s_*/v)^6/12$ and sum dyadic shells. This is the
comparison of A/overlap_thermal_flow_comparison_dec24 §1 with
the all-mass version in A/overlap_current_flow_sea_dec24 §2.

For the upper side of (P1) apply the shifted open-tile comparison
of F/pressure §2 to $C_m(b)$. Its trace norm costs $CS/b$
and all seam weights and bins cost $C(1+\beta)S$. The proof
uses only $b^{-1}\le\beta$ and still glues untwisted tiles.
Changing the three spatial spin seams costs another $CS/b$ by
A/overlap_spin_pressure_dec25 (1). This proves the upper bound,
since $\beta S=o(M)$. The middle inequality is slotwise, including
the compulsory $h$ slots.

## 2. Two holomorphic paths on one spinor space

Fix $U\in\mathcal G$. In the periodic frame write
$U_e=g_x\exp X_e\,g_y^{-1}$, $\|X_e\|\le C\sqrt{\ell/\beta}$.
Use the double-wrap representative and the **four-AP** smooth
reference $Q$ of F/anchors (2). In particular $Q_e=1+O(1/N)$
off the outgoing wraps $E$, the corrected face chords are
$O(N^{-2})$, and the reference has precisely $2h$ complex
null vectors, with remaining count through $t$ at most $CVt^4$.

Take independent redraws $Y_e$ on the wraps, uniform in Lie
algebra balls of radius $\beta^{-1/2}$. For $|z|\le4$ set
$$
 L_e(z)=\begin{cases}
 Q_e\exp\!\left[z\log(Q_e^{-1}\exp X_e)\right]&e\notin E,\\
 Q_e\exp(zY_e)&e\in E ,
 \end{cases}
 \qquad
 K(z)=\Gamma D_{\mathrm{AP}}(L(z)),\qquad
 T(z)=\Gamma D_{\mathrm T}(\exp(zX)).
$$
The last path uses **all original** framed links including the old
wraps. Keep inverse reverse hops and the complexified adjoint.
Analytically continue the Wilson sign by twice its positive
contour projection minus one. The same rectangle of F/pressure
§4 works for both paths. At $z=0$ their Hermitian Wilson kernels
have absolute spectrum in $[1/\sqrt2,13]$, and changes along
either path are $O(\sqrt{\ell/\beta})$ in norm. The resolvents
on that contour stay uniformly bounded on a neighborhood of the
disk by the Neumann series.

Furthermore, on this complex disk
$$
                           \|K(z)-T(z)\|_1\le CS.                   \tag{P5}
$$
Here $\|\cdot\|_1$ is trace norm. On every nonwrap, the difference
of the links is $O(1/N)$ by bounded derivatives on the common
log chart at the identity, also for their inverses and adjoint
transports. The remaining hops, including all differences of spin
cuts, number $O(S)$ and have bounded norm and rank per hop.
Sum the Wilson differences, using $V/N=S$, and apply the contour
resolvent identity. There is no assertion of finite rank for a
difference of signs.

## 3. An invertible denominator and a fixed-rank numerator

Let $P$ project onto $|T(0)|\le R^{-1}$, let $P_0$ project onto
$\ker K(0)$, and put
$$
 J=P\,\mathrm{sign}(T(0))/R,\qquad
 L_*(z)=T(z)+J,\qquad
 f(z)=\frac{\det(K(z)+uP_0)}{\det L_*(z)} .
$$
The free thermal operator has no zero and $\operatorname{rank}P\le
CV/R^4$ by the thermal mesh count. With $\Lambda=|T(0)|+R^{-1}$,
A/overlap_path_form_dec20 (3) on this very thermal path gives
$\|\Lambda^{-1/2}(T(z)-T(0))\Lambda^{-1/2}\|\le1/32$.
At zero the normalized denominator matrix has modulus one on $P$
and at least $1/2$ on the complement. The least singular value of
$L_*(z)$ is therefore at least $15/(32R)>u$ on the disk, including
nonreal $z$. In particular $f$ is holomorphic there.

Write $D_* = 1+RS+V/R^4$. Then
$$
          \sup_{|z|\le4}\log|f(z)|\le CD_*,
          \qquad -\log|f(0)|\le CD_* .                              \tag{P6}
$$
For the first assertion use $|\det(1+E')|\le\exp\|E'\|_1$
with $E'=(K-T+uP_0-J)L_*^{-1}$, (P5) and
$\|J\|_1\le CV/R^5$, $\|uP_0\|_1=2hu$.
For the second, write $\mathcal L_u(A)=\sum_i\log\max(u,\sigma_i(A))$
over all complex singular slots. This is trace-norm Lipschitz with
constant $1/u$ by the ordered singular-value inequality in
A/overlap_spin_pressure_dec25 §1. At zero
$$
 0\le \mathcal L_u(K(0))-\log|\det(K(0)+uP_0)|
       \le\int_0^u CV t^4\,dt/t .
$$
Indeed the lifted zeros contribute exactly $2h\log u$ on both
sides. Compare $\mathcal L_u(K(0))$ to $\mathcal L_u(L_*(0))$
by (P5) and the size of $J$. The latter is the log absolute
determinant, proving (P6).

For real $z\in I=[1-\beta^{-6},1]$ set
$U'_e(z)=g_x L_e(z)g_y^{-1}$. It is in the original corrected
collar by telescoping from $Q$. Thus $\dim\ker K(z)\ge2h$ by
A09. At such $z$ one has
$$
          |\det(K(z)+uP_0)|\le u^{2h}c_h(U'(z))^2.                  \tag{P7}
$$
If the kernel is larger, both sides vanish. For exact nullity
$2h$, in a unitary eigenbasis with kernel isometry $W$, the
determinant polynomial in $u$ starts at degree $2h$ by the
zero columns and ends there by the rank of $P_0$. Its coefficient
is the product of the nonzero eigenvalues times
$\det(W^\dagger P_0 W)\in[0,1]$ as a multiplier.
Taking absolute values gives (P7), even at orthogonality. The
square cancels after taking the positive square root in the
one-Majorana convention. No assumption about following a moving
kernel enters the construction.

Normalize $f$ by $e^{-CD_*}$ to have modulus at most one.
By (P6) Jensen at radius $7/2$ counts $O(D_*)$ zeros through
radius three. Choose a circle of radius $2<r<3$ missing zeros
and divide by the factors $r(z-\zeta)/(r^2-\bar\zeta z)$ for
the enclosed zeros with multiplicity. The remaining negative log
modulus is nonnegative harmonic, bounded on $I$ by three times
its center value by Harnack, hence by $CD_*$. Each removed factor
costs at most $C+6\log\beta$ in average negative log on $I$,
by integration of $-\log|z-\mathrm{Re}\,\zeta|$. Consequently on
at least half the interval, $\log|f(z)|\ge-C\ell D_*$.

There $\log|\det L_*(z)|\ge \mathcal L_u(K(z))-CD_*$
by the same trace comparison. Combine this with (P7) to get
$u^h c_h(U'(z))\ge e^{-C\ell D_*} C_0(u;U'(z))$.
On those fields the remaining slots are positive, so for every
$0\le m\le1$ their clip losses can only decrease. Simultaneously,
$$
 \max(m,u)^h p_m^\natural(U'(z))\ge
             e^{-C\ell D_*} C_m(u;U'(z)).                           \tag{P8}
$$
The correction $uP_0$ is confined to the holomorphic proof and
does not enter the target gauge integral.

## 4. Pushforward without changing the pressure

Use F/pressure (6)–(8) with this frame. For completeness its
maximum-chord Lipschitz and differential costs are $CR$ by the
averaged paths of length $O(R)$ and the normalization away from
zero in A/overlap_path_frames_dec20 §2. First keep the wraps and
move the nonwraps only. Subtract their values at $z=1$ and
integrate the $z$ derivative to see that this displacement is
$O(\beta^{-6})$ with Lipschitz constant $CR\beta^{-6}<1/2$ on
$\mathcal G$. The same derivative bound holds in smooth frame
charts. This gives injectivity and an absolute Haar log Jacobian
cost $CVR\beta^{-6}$ by the trace series. All intermediate faces
are close to identity, so the change of log weight is at most
$CV(1+\beta)\beta^{-6}$. Now fix the image and redraw the wraps.
The conditional Haar density is at most $(C\beta^{3/2})^{|E|}$
by the exponential chart, with the frame recovered from the
preimage. Only $O(S)$ faces change, each costing at most
$C(1+\beta)$ in the upper comparison by the new corrected collar.
Extend by positivity and integrate out the old wraps. Thus for
every nonnegative test $g$ and fixed $z\in I$,
$$
 \int_{\mathcal G}\mathbb E_Y g(U'(z))\,d\mu_0(U)
       \le e^{C(V\beta^{-5}+\beta S)}\int g\,d\mu_B.                 \tag{P9}
$$
Also, on the entire interval
$$
 |\log C_m(u;U'(z))-\log C_{m,\mathrm T}(u;U)|
             \le CR(S+V\beta^{-6}).
$$
Use (P5) and the norm change of $T(z)$ from $T(1)$.
For $D_m$ the difference acquires only a factor $1-m$.

Take $g=p_m^\natural$ in (P9) and average in $z$.
On the good half for each input and redraw use (P8), the last
comparison, then (P4). All costs
$\ell D_*+V\beta^{-5}+\beta S+V\ell s_*^4+1$ are $o(M)$
as $\beta\asymp\log N$. Applying (P3) and $b\ge u$ proves
the lower side of (P1). Only a positive lower integration
subset was selected. The actual ensemble on each side includes
every component. The thermal spin, free floor, anchor and
auxiliary tilt have all disappeared from (P2).
