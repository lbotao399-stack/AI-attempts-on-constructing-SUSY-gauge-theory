# A split charged resonance on the four-AP lattice

This is a finite-dimensional analytic proof. The Lean files check projection differentiation, the Haar estimates and the central scalar coefficient in §2 separately. They do not formalize the Fourier construction below. Paths, line ranges and hashes are in SOURCES.tsv.

## 1. Scope and conclusions

Use the U01 half overlap on the periodic link lattice of side $N$, with **all four antiperiodic spin seams**, $4\mid N$, $V=N^4$. This includes $32\cdot3^j$. Write $c_1,c_2,\ldots$ for the increasing quartet singular heights, $v_i=c_i^2$. Work only in the positive collar connected to a flat configuration. Here the index is zero and the complete-quartet product applies. Heights equal to one can be padded as usual. The following facts concern the original matrix before any auxiliary transfer.

* At each such $N$ there is a **single positive link**, a one-parameter Cartan left translation on it, and an open set of transverse parameters of positive Haar measure where the lowest isolated quartet has an interior, positive, nondegenerate minimum. With a fixed isolation level for the patch, the local conditional deletion density has infinite negative variation. The same holds for the one-mark density.
* Uniformly for sufficiently large $N$ and $0<R\le R_0$, there are positive-measure open sets of complements of one link where throughout its entire three-dimensional radius-$R$ chart the first quartet is strictly positive and isolated, with $c_1\asymp R/V$, $c_2\ge 4\sup c_1$ and $|\partial c_1|\le C/V$ for bounded-speed single-link changes. Constants are independent of $N,R$. The chart may be centered at the first staple. In particular an essential-supremum transverse sublevel constant at radius $R$ must cost at least order $(V/R)^\alpha$, even on separated quartets if the isolation threshold can track that scale.
* Arbitrary-center reverse Hölder fails for the **coupled** one-mark weight on a fine-link chart as $\beta\to\infty$. The proof keeps a genuine spectator product. It does not concern a bound only on balls centered near the conditional mode.

The measure of the open sets need not be uniform. None of these facts forces large **integrated** mass in the original problem.

## 2. An exact two-by-two reduction

Use diagonal fundamental links $\operatorname{diag}(e^{i\theta_\mu/2},e^{-i\theta_\mu/2})$. Adjoint angles are $\pm\theta_\mu$ and zero. Add $\pi/N$ to **every** $\theta_\mu$ to cancel the AP seam on the two charges. Conjugating each charged shift by the opposite AP plane wave now gives periodic shifts with the residual angles below. The neutral sector retains all AP seams. Label the three spatial directions $1,2,3$ and time $4$ in the order of the U01 matrices. Set $k=\pi/2$, and use residual angles
$$
 (u\cos(kx_3),\ u\sin(kx_3),\ p,\ 0).
$$
These are actual links. Each plaquette has chord $O(|u|)$, so the density is strictly positive for small $u$ by positivity of the collar convolution near identity. The path to the compensated flat field preserves the Wilson gap. In the flat symbol $X=B+i\gamma\cdot\sin q$, $B=\sum(1-\cos q_j)-1$, we have $X^*X\ge1$. The perturbed $X$ is within $C(|p|+|u|)$ in norm. The U01 polarity series equals the sign there by the scalar binomial series on the spectrum, so
$$
 D=(1+X(X^*X)^{-1/2})/2.
$$
The flat half overlap has only the zero of its symbol at $q=0$, growing as $|q|/2$. Thus the flat kernel has dimension eight and every other singular value is $\ge c/N$.

On the positive charge take zero periodic momentum in directions $1,2,4$. The U01 spin matrices give
$$
 X=\begin{pmatrix}B&A\\-A&B\end{pmatrix},\qquad
 A=\sigma_3\sin(q_3+p)+\sin u
 \begin{pmatrix}0&e^{-ikx_3}\\e^{ikx_3}&0\end{pmatrix},
 \qquad B=1-\cos u-\cos(q_3+p).
$$
Indeed at every site just one of the first two residual angles is $\pm u$ and the other vanishes. Here $q_3$ is the periodic Fourier multiplier. A constant spin rotation gives the direct sum $B+iA$, $B-iA=(B+iA)^*$. The first summand preserves each pair (up at $q$, down at $q+k$). Put $d=1-\cos u$, $s=\sin u$, so $s^2=2d-d^2$. The pair with $q=0$ has matrix
$$
 M(p,u)=\begin{pmatrix}d-e^{-ip}&is\\ is&d-i e^{ip}\end{pmatrix}.
$$
The pair at $q=-k$ after interchange has matrix $M(-p,u)$. On the opposite charge the signs of $u,p$ both reverse. Changing the sign of $u$ alone is a diagonal conjugation. Taking the adjoint preserves heights. These operations count exactly four copies of each low height. All other modes stay away from zero for small parameters at fixed $N$, uniformly by $c'/N$ if $N(|p|+|u|)$ is sufficiently small.

For the polar unitary $T$ of $M$, write
$$
 w=\det M/|\det M|,\quad L=(\operatorname{tr}M^*M+2|\det M|)^{1/2},\quad
 T=(M+w\operatorname{adj}(M^*))/L.
$$
An SVD gives the last equality, since $w\operatorname{adj}(M^*)=|\det M|(M^*)^{-1}$ exchanges the two positive singular values in the same frames. The simple eigenvalue near $-1$ is $-\exp(-if(p,d))$. Its real phase is analytic locally in $p,d$ because the trace and determinant depend analytically on $p,d$ and at the origin the other eigenvalue is $-i$. In particular $f(p,0)=p$. At $p=0$ the exact identities and first-order terms are
$$
 \det M=i+(1-i)d,\quad \operatorname{tr}M=-1-i+2d,\quad
 \operatorname{tr}M^*M=2+2d,\quad w=i+d+O(d^2),\quad L=2+O(d^2).
$$
Then $\operatorname{tr}T=(\operatorname{tr}M+w\overline{\operatorname{tr}M})/L$ gives
$\det(1+T)=1+w+\operatorname{tr}T=3(1+i)d/2+O(d^2)$.
The central determinant, norm and derivative of this scalar defect formula are checked in [Sprint25Helix](../XuGap/Sprint25Helix.lean). Dividing by the other factor $1-i+O(d)$ gives
$$
 f(p,d)=p+3d/2+O((|p|+d)^2).
$$
Hence the two quartet heights are $|\sin(f(\pm p,d)/2)|$. There is an analytic root $p_*(d)=-3d/2+O(d^2)$ of $f(p,d)=0$. For positive small $d$, $f(-p_*(d),d)=3d+O(d^2)>0$. At this root there is exactly one zero quartet, separated from the next one. This is the missing splitting step. No perturbation argument about ordered eigenvalues at the original doublet is needed.

## 3. A one-link fold with positive conditional mass

Fix $N$ and the root above. Write $P$ for the orthogonal kernel projection. Add the same residual temporal angle $t$ on every temporal link. In each compensated charged sector at temporal frequency zero, $X'(0)=\pm i\gamma_4$. At the flat point, on the constant charged spinors, $D'(0)=\pm i\gamma_4/2$ by direct differentiation of the free symbol. At the static root $\gamma_4 X\gamma_4=X^*$ in that frequency, so $\gamma_4D\gamma_4=D^*$ and $P$ commutes with $\gamma_4$ and charge. The split kernel lies within $o(1)$ of the eight-dimensional flat space as $d\downarrow0$ at fixed $N$ (spectral projection onto that whole isolated space is continuous). Thus $\|PD'(0)P\|\ge 1/3$ for small $d>0$. The derivative is a sum over $V$ individual link velocities. For some temporal link $e$, its individual derivative $B_e$ satisfies $\|PB_eP\|\ge1/(3V)$.

Vary only that link by $t$ in adjoint-angle units. The squared height $v$ of the isolated quartet is analytic even at the zero. Indeed the rank-four Riesz projection $P(t)$ of $D(t)^*D(t)$ is analytic, and the four heights coincide by the overlap symmetries and the index-zero parity. In an analytic orthonormal frame of its range, $D(t)$ has constant term zero and linear term the compression of $B_e$. Normality makes this range reducing. Hence
$$
 v(t)=\tfrac14\|PB_eP\|_{\rm HS}^2 t^2 + O(t^3).
$$
The frame derivatives drop out since $DP=PD=0$. This proves positive curvature for the squared height at the isolated zero.

For every nearby static $p$, $v_p(t)=v_p(-t)$. In the compensated charged representation reflect periodic time about the midpoint of $e$. This sends the temporal forward shift with defect $t$ to the adjoint of the forward shift with defect $-t$, and fixes the spatial shifts. Conjugate spin by $\gamma_5\gamma_4$ to reverse just $\gamma_4$. This intertwines the two Wilson matrices and thus their polar overlaps. The neutral sector is unchanged by the defect. Detune $p$ slightly from $p_*(d)$, staying inside the separation gap. Then $v_p(0)>0$, $v_p'(0)=0$, $v_p''(0)>0$, and $c=\sqrt v$ has a positive nondegenerate minimum. Choose a fixed $\delta$ strictly between the two heights and shrink the neighborhood.

The one-link left-translation curve has a smooth local transverse section with positive Haar Jacobian. The implicit function theorem now applies at a **simple quartet height**, giving an open transverse set, including non-Abelian configurations, with an interior fold $c(s)=c_*+\kappa(s-s_*)^2/2+O(|s-s_*|^3)$, $\kappa>0$. The undivided spectator product stays strictly positive. For the local Haar-disintegrated deletion weight $m(s)\,ds$, each such fiber contributes
$$
 \frac{\sqrt2\,m(s_*)}{\sqrt{\kappa}}(c-c_*)^{-1/2}(1+O(\sqrt{c-c_*}))
$$
from the right. The one-mark version multiplies the leading coefficient by $1-c_*^2>0$. This integrable singularity is essentially unbounded, and has infinite downward variation on any interval extending to its right. Adding other nonnegative sheets cannot bound its essential supremum or its downward variation to a later finite Lebesgue point. A positive smooth conditional likelihood preserves the result. There is no assertion that every flow or every history has such a fold.

## 4. An entire link ball trapped on the volume scale

The following estimates use the finite Fourier basis and a rank-bounded resolvent insertion. They avoid assigning an $\ell^\infty$ bound to an arbitrary $\ell^2$ perturbation of a plane wave.

### A uniform local inverse

For the compensated flat $D_f$, let $P_f$ be its eight-dimensional null projection and let $G_f$ be the inverse on the complement extended by zero. Uniformly in $N$,
$$
 \|G_f\|\le CN,\qquad \sup_j\|G_f e_j\|_2\le C .
$$
The second bound follows by Fourier expansion of each site-spin-color unit vector. The squared norm is bounded by a constant times $1+V^{-1}\sum_{q\ne0}|q|^{-2}$ on the shifted grids in the Brillouin zone, with each grid origin omitted when present. In shells of mesh radius $l/N$, the count is $O((l+1)^3)$, and the first nonzero radius is at least $c/N$. The normalized sum is bounded. The same estimates hold for the adjoint.

Take a helical base $D_0$ with $|p|+|u|=o(1/N)$ and let $P$ span the two split quartets, $Q=1-P$. By the explicit pairs of §2, $P$ has an orthonormal basis in a fixed number of Fourier modes, so $\|Pe_j\|\le C/\sqrt V$. Write $G=Q(D_0|_Q)^{-1}Q$ for the inverse extended by zero, with $\|G\|\le CN$. The identity
$$
 G=QG_f+G(D_f-D_0)G_f+GP_f
$$
follows by inserting $1=D_fG_f+P_f$. Since $\|D_f-D_0\|\le C(|u|+|p|)$, application to $e_j$ gives $\sup_j\|Ge_j\|\le C$, and likewise for $G^*$. All bounds hold uniformly once $N(|p|+|u|)$ is below a small absolute constant.

Change one link by distance at most $2R$ from this base, and put $E=D-D_0$. Then for a fixed contour enclosing the positive Wilson spectrum separated from the negative one,
$$
 E=\gamma_5\frac1{2\pi i}\oint(z-H)^{-1}(H-H_0)(z-H_0)^{-1}\,dz .
$$
The factor is exact because $D=(1-\gamma_5)/2+\gamma_5\Pi_+(H)$. Each insertion $H-H_0$ acts only between a bounded number of endpoint slots, has operator norm $O(R)$, and the contour and resolvent norms are uniform. Resolvent columns and rows have uniformly bounded $\ell^1$ norms. For detail, conjugate $H$ by multiplication by $\exp(\lambda\,\mathrm{dist}(\cdot,y))$ using torus graph distance. The change is $O(e^\lambda-1)$ in operator norm by the bounded row and column sums of the nearest-neighbor stencil. A sufficiently small fixed $\lambda>0$ preserves the contour bound by Neumann inversion, giving exponential decay from $y$ and a summable four-dimensional majorant. Thus $E$ is an integral of boundedly many outer products of columns with bounded $\ell^1$ norms, with coefficients $O(R)$. The same statement holds with coefficients $O(1)$ for any unit-speed single-link derivative of $D$, by inserting the derivative between the two current resolvents.

In particular, using the preceding column estimates on those factors, with $\|\cdot\|_1$ now denoting **trace norm**,
$$
 \|G E\|_1+\|E G\|_1\le CR,\quad
 \|P E P\|\le CR/V,\quad
 \|EP\|+\|PE\|+\|GEP\|+\|PEG\|\le CR/\sqrt V .
$$
For example, $\|Gx\|\le C\sum_j|x_j|$ for each such column, and $\|Px\|\le C\sum_j|x_j|/\sqrt V$. No global $O(1)$ inverse is used.

### Separating the two quartets

Let $T=Q D Q|_Q$. For small fixed $R_0$ the estimates give
$$
 \|T^{-1}\|\le CN,\quad
 \|T^{-1}QEP\|+\|PEQ T^{-1}\|\le CR/\sqrt V,\quad
 \left|\log|\det(T)/\det(D_0|_Q)|\right|\le CR .
$$
These follow from $T^{-1}=(1+GEQ)^{-1}G$ on $Q$ and the right-hand version, and the trace expansion for $\log(1+GEQ)$ with $\|GEQ\|_1\le CR<1/2$. For the Schur complement $L=PDP-PEQT^{-1}QEP$ one obtains
$$
 \|L-D_0|_P\|\le C_0 R/V.
$$
Indeed the cross term costs $O(R^2/V)$. The exact factorization
$$
 D=\begin{pmatrix}1&PEQT^{-1}\\0&1\end{pmatrix}
   \begin{pmatrix}L&0\\0&T\end{pmatrix}
   \begin{pmatrix}1&0\\T^{-1}QEP&1\end{pmatrix}
$$
compares each ordered singular value to the middle factor within multiplicative $1+O(R/\sqrt V)$ in both directions, by min-max and the identical inverse shear bounds.

Set $h=R/V$ and take a fixed $A>100(1+C_0)$, chosen **after** the uniform constants above. Use $d=22Ah/3$, $p=-9Ah$, and $u=\arccos(1-d)$ in §2. Then the base heights are $Ah+O(A^2h^2)$ and $10Ah+O(A^2h^2)$, since $3d/2=11Ah$. Also $N(|u|+|p|)=O(\sqrt{A R}/N)$. For all large $N$ uniformly in $0<R\le R_0$ the preceding estimates apply. Singular value perturbation of $L$, the lower bound on $T$ and the shear comparison give, with room to spare,
$$
 0.9Ah < c_1 < 1.1Ah,\qquad 9Ah < c_2 < 11Ah.
$$
Choose the temporal link for the chart. At the base all temporal plaquettes are identity, so the first staple equals the base link. The radius-$R$ exponential ball stays in the $2R$ perturbation range (using fundamental angular distance). All affected plaquettes are inside the positive collar if $R_0$ is small. Index zero persists on the whole ball. One may set the isolation level to $3Ah$. The strict inequalities persist on open neighborhoods of the complementary links by compactness of the closed chart at each fixed $N,R$, allowing the staple to move with the complement.

For any normalized singular pair $D\psi=c_1\phi$, $D^*\phi=c_1\psi$, the $Q$ equation gives
$\|Q\psi\|\le CNc_1+CR/\sqrt V\le C_A R/\sqrt V$ and likewise for $Q\phi$. Both vectors therefore have entries bounded by $C_A/\sqrt V$. The derivative insertion above gives $|\langle\phi,D'\psi\rangle|\le C_A/V$. Averaging the real parts over the quartet gives $|c_1'|\le C_A/V$ by the trace derivative of $v_1$ and $c_1>0$. The estimate persists with twice the constant on smaller open neighborhoods by continuity and compactness. This is an upper bound on velocity. It supplies no positive uniform transversality.

### Consequences for sublevel and cofactor claims

On the entire ball at $t=(2AR/V)^2$ the punctured sublevel probability is **one**, for any normalized positive density there. This includes the conditional deletion density and the original marked density. For $\nu(t)\le A_R t^{\alpha/2}$ this forces
$$
 A_R\ge(V/(2AR))^\alpha .
$$
With $R=\rho/\sqrt\beta$, $\Lambda\asymp N^{-1}\log N$ and $1/q'=1-1/q$, even $K_q\ge1$ gives growth at least a constant times
$N^{3\alpha/q'+p-2}(\log N)^{3\alpha/(2q')-(p-2)}$
for $K_q A_R^{1/q'}\Lambda^{\alpha/q'-(p-2)}$ when $\beta\asymp\log N$. This refutes the pointwise ball-uniform proposal for $p>2$ and $q>1$, also for the larger logarithmic window of G1856. It says nothing about how often such complements occur. It does not refute an estimate restricted to a larger fixed isolation level that excludes this two-scale example.

Finally $|\det D|=|\det L|\,|\det T|$ stays within fixed positive factors of its base value by the eight singular values of $L$ and the high determinant bound. The same is true for the positive Pfaffian $P_0=|\det D|^{1/2}$, for $P_0/v_1$ and for $(1-v_1)P_0/v_1$ on this strictly positive ball. This comparison is local to the example. No quotient is taken at a zero.

Fix now a small **constant** $R$ in this construction. In the actual one-link gauge marginal with all other links fixed, all six staples are equal at the base. In exponential coordinates $z$ relative to the base link the gauge factors depending on it are $e^{6\beta\cos|z|}$ times a smooth positive bounded factor with bounded inverse (Haar Jacobian and the six collars). Choose $|z_0|=R/2$ and take balls $z_0+\rho\beta^{-1/2}B_1$ inside the chart. The Taylor remainder of the exponential's logarithm after its linear part is $O(1)$ on the ball. Therefore the actual weighted density, including the marked cofactor, is comparable up to constants and a common scalar to $e^{\tau x_1}$ on $B_1\subset\mathbb R^3$, where $\tau=6\rho\sin(R/2)\sqrt\beta$ after rotation. Its mean is $3(\tau\cosh\tau-\sinh\tau)/\tau^3$ by integrating the sections of area $\pi(1-x_1^2)$. The $L^q$-to-mean ratio is of order $\tau^{2(1-1/q)}$ for fixed $1<q\le\infty$. This is divergence on genuine fields, and continuity gives open sets at fixed $N,\beta$. For a successful conditional history chart as in the pinned conditional paper, its Hessian bounds replace this Taylor calculation whenever the ball center stays a fixed distance from the mode. An arbitrary-center claim for the bare gauge-plus-cofactor law already fails without any auxiliary history. No typical-history or collective-flow conclusion follows.
