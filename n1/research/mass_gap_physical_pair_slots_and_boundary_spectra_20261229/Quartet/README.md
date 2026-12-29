# A split quartet, a one-link fold and a punctured shell on the four-AP lattice

All assertions here concern the actual finite half overlap. Take $4\mid N$, $N\ge4$, $V=N^4$, all four spin signs negative, periodic fundamental links, zero imposed twist and finite $\beta\ge0$. Write $s=\sigma_1(D)$ and count the $\sigma_j$ with complex multiplicity. The gauge factor is the full $g_\beta$ of [U01, lines 51–73], including the smooth collars. Use normalized product Haar $H$ and the original divisor $Z_0=\int g_\beta\operatorname{Pf}(CD)\,dH$. The source keys and ranges are in [SOURCES.tsv](SOURCES.tsv).

**Conclusions.** A single temporal link has a positive interior minimum of $s$ with positive curvature on an open set of transverse data where $\sigma_4<\sigma_5$. The corresponding one-dimensional conditional deletion density has infinite downward variation. Separately, there are constants $\delta,c,c'>0$ at this cutoff such that, for all sufficiently small $r>0$,
$$
 \mu_0(r/4<s<r,\ \sigma_5>\delta)\ge c r^6,\qquad
 \widehat\omega(r/4<s<r)\ge c' r^4.                               \tag{A}
$$
Here $\mu_0$ is the vacuum probability and $\widehat\omega$ is the undivided isolated deletion measure
$$
 {\bf1}_{s\le\delta<\sigma_5}\,g_\beta\prod_{j>1}c_j^2\,dH/Z_0
$$
on the index-zero patch, with $c_j$ ordered by **quartet**. The second inequality also holds, with a changed constant, after multiplication by $1-s^2$. In particular the punctured vacuum inverse sixth moment diverges, as does the punctured deletion inverse fourth moment. These lower bounds have no claimed uniform constant as $N$ or $\beta$ grows. They are scalar statements. They give no lower bound for a specified signed two-row observable.

## Counting the low slots

Use [U01, lines 75–124] with $X$ the Wilson matrix before grading, $T=X(X^*X)^{-1/2}$ and $D=(1+T)/2$. The free Wilson square lies in $[1,49]$ [Wilson, lines 24–54]. We work in a small neighborhood with a Wilson gap and $\|X\|<16$, where the defining series gives this polar formula. The overlap is normal and $\gamma_5D\gamma_5=D^*$. Each nonreal eigenvalue has even multiplicity and a conjugate partner [Spectral, lines 19–64]. At zero, the two chiral dimensions are even by the same antiunitary, which preserves chirality. They agree on this index-zero neighborhood by continuity of the index from the flat field. Thus a separated cluster of four low singular slots has just one height, also at zero. The vacuum factor on it is $s^2$ times the spectator product by [Spectral, lines 66–119].

Take fundamental links with entries $e^{\pm i\theta_\mu(x)/2}$ and
$$
 \theta_\mu(x)=\pi/N+\alpha_\mu+
 u\big(\cos(\pi x_3/2),\sin(\pi x_3/2),0,0\big)_\mu .
$$
On charge $\epsilon=\pm1$ use the spinor factor $\exp(-i\epsilon\pi\sum_\mu x_\mu/N)$. Its wrap sign cancels the spin seam, leaving periodic shifts with the residual adjoint angles multiplied by $\epsilon$. The neutral color still has the four AP signs. At $\alpha=u=0$ only the two charged constant modes in these frames are null, each with four spin slots. The remaining free momenta are separated from the unique zero of the free symbol. The eight-slot projection persists on a small closed parameter ball, along with the positive collar. We keep the ball small throughout, allowing its radius to depend on $N$.

In the free symbol $X(q)=(-1+\sum_j(1-\cos q_j))1+i\gamma\cdot\sin q$, a zero of $D$ requires all sines zero and the scalar part negative, hence $q=0$ modulo $2\pi$. First set $\alpha=(0,0,p,0)$ and $k=\pi/2$. On positive charge, at zero momentum in directions $1,2,4$, a constant spin rotation gives $B+iA$ and its adjoint as in [HelixNote, lines 27–38]. Indeed the spatial upper-right blocks of $\gamma_j$ are $-i\sigma_j$. Explicitly $B=d-\cos(q_3+p)$ and $A$ has diagonal $\pm\sin(q_3+p)$ and conjugate off-diagonals, with $q_3$ the Fourier multiplier and $d=1-\cos u$. The upper off-diagonal entry in $A$ is $\sin u\,e^{-ikx_3}$, so the up frequency $q$ pairs with the down frequency $q+k$. The two pairs carrying the low eigenvalues are
$$
 M(p,u)=\begin{pmatrix}d-e^{-ip}&i\sin u\\i\sin u&d-i e^{ip}\end{pmatrix},
 \qquad M(-p,u)
$$
where the second pair uses $q=-k$ with the slots interchanged. Its companion in the adjoint block has conjugate eigenphases. The opposite charge interchanges the two pairs, up to changing $u$ to $-u$, a diagonal conjugation. Consequently **each branch contributes four slots**, including the two spin blocks and both charges. Equal branch heights give eight slots.

Let the polar eigenvalue of $M$ near $-1$ be $-e^{-if(p,d)}$. The eigenvalue is simple in this two-by-two matrix. Its phase is real analytic in $p,d$ near the origin, since the trace and determinant of the polar factor are analytic there and even in $u$. At $d=0$ its phase is $p$. At $p=0$ use $\sin^2u=2d-d^2$. Then
$$
 \det M=i+(1-i)d,\qquad \operatorname{tr}(M^*M)=2+2d.
$$
Put $w=\det M/|\det M|$ and $L=\sqrt{\operatorname{tr}(M^*M)+2|\det M|}$. The polar factor is $(M+w\,\operatorname{adj}(M^*))/L$ by singular value decomposition. At $d=0$ the derivatives of $|\det M|,w,L$ are $-1,1,0$ respectively. Using $m=\operatorname{tr}M=-1-i+2d$, the defect $1+w+(m+w\overline m)/L=\det(1+T_{\rm pair})$ has derivative $3(1+i)/2$ [HelixLean]. Divide by the second factor $1-i$ and use $(1-e^{-if})'=if'$ at $f=0$. Thus
$$
 f(p,d)=p+\tfrac32d+O((|p|+d)^2).
$$
The two heights are $|\sin(f(\pm p,d)/2)|$. On the analytic zero $p_*(d)=-3d/2+O(d^2)$, the other phase is $3d+O(d^2)$. At fixed small $d>0$ the kernel has exactly four slots. This resolves the degeneracy before any differentiation of the ordered lowest height.

## The one-link minimum

At this root write $P$ for the null projection and $P_f$ for the original eight-slot projection. Let $B_{\rm all}$ denote the derivative when every temporal **adjoint** angle increases at speed one. On the flat charged constant space $B_{\rm all}(0)=J/2$ with $J=i\epsilon\gamma_4$ in each charged block. On the time-frequency-zero space at the static root, $\gamma_4 X\gamma_4=X^*$. Thus $\gamma_4$ preserves the kernel of the normal overlap. Charge does as well. In particular $J$ acts isometrically on $\operatorname{ran}P$. For a unit vector $x$ there,
$$
 \|P B_{\rm all}(u)x-Jx/2\|
 \le \|B_{\rm all}(u)-B_{\rm all}(0)\|
    +\|(B_{\rm all}(0)-J/2)(1-P_f)x\|=o(1).
$$
Extend $J$ by zero on neutral color. The second term tends to zero by continuity of the **eight**-slot projection containing $P$. We require no limit for the individual four-slot frame. Since $B_{\rm all}=\sum_e B_e$ over $V$ temporal links, some $e$ has $\|PB_eP\|\ge1/(3V)$.

For a change $t$ on this link alone, the rank-four Riesz range of $D(t)^*D(t)$ reduces $D(t)$. In an analytic orthonormal frame its compression starts with $tPB_eP$ because $DP=PD=0$ at the root. Hence the analytic squared height $v=s^2$ satisfies
$$
 v''(0)=\tfrac12\|PB_eP\|_{\rm HS}^2\ge 1/(18V^2).
$$
In the compensated charged frames reflect time through the midpoint of the chosen bond. The temporal shift with defect $t$ goes to the adjoint shift with defect $-t$. The spatial shifts are unchanged. Spin conjugation by $\gamma_5\gamma_4$ changes only the sign of $\gamma_4$ among the four generators. The neutral block has no defect. Thus $v_p(t)=v_p(-t)$ also for nearby static detunings. Choose $p\ne p_*$ close enough that $0<s(0)<\sigma_5(0)$ and $v''(0)>0$. Now $s''(0)=v''(0)/(2s(0))>0$. The fundamental circle parameter in [CartanLean] is $t/2$.

Apply the implicit function theorem to $\partial_t s$ in a one-link flow box. Shrink it around this positive minimum so one threshold separates the first quartet everywhere. Haar has a positive smooth density in the box, and both the gauge factor and spectator product stay positive. For each nearby transverse parameter the two sheets contribute
$$
 \sqrt{2/\kappa}\,m(t_*)\,(s-s_*)^{-1/2}
 \left(1+O(\sqrt{s-s_*})\right),\qquad s\downarrow s_* ,
$$
where $\kappa=s''(t_*)$ and $m$ includes the Haar Jacobian and the full deletion weight in that parameter. For conditional probabilities divide by the fiber mass as well. Essential unboundedness to the right of $s_*$ followed by a finite Lebesgue point forces infinite downward variation. This persists for the one-mark weight and positive smooth likelihoods. It concerns disintegration along this circle. An average over transverse coordinates may smooth the singularity.

## A uniform fifth gap on a small four-parameter ball at fixed cutoff

For (A) the existence of a zero on a thin Abelian family would be insufficient. We adapt the winding and slicing argument of [Thermal, lines 16–26, 50–60]. The next step supplies the separation directly on the finite AP lattice.

Write $\alpha=(b,\tau)$, $b\in\mathbb R^3$. Time translation invariance keeps all eight low slots in the charged zero time frequency. At this frequency, on each charge,
$$
 \gamma_4 X=K+i\epsilon\sin\tau,\qquad K=K^* .
$$
Indeed the Wilson scalar includes $1-\cos\tau$ and all the spatial difference terms become Hermitian after multiplication by $\gamma_4$. Thus the imaginary part of $\gamma_4 T$ is $\epsilon\sin\tau\,(K^2+\sin^2\tau)^{-1/2}$. If $\sin\tau\ne0$ this is definite, whereas $Tx=-x$ would give a real expectation of $\gamma_4 T$ on $x$. So every zero in this small ball lies at $\tau=0$.

At $\tau=0$ the same constant spin rotation gives the positive-charge blocks $B+iA$ and $(B+iA)^*$ for **all** small $b$. Write $T_+$ for the polar factor of the first block, $E$ for its two-dimensional spectral projection near $-1$, and
$$
 F(b,u)=\tfrac i2\operatorname{Tr}_{E}\log(-T_+|_E)
$$
with logarithm near $1$. This is a real analytic cluster trace by a fixed local contour. At $u=0$ the two phases are opposite for all small $b$, by the two eigenvalues of $\boldsymbol{\sigma}\cdot\sin b$, hence $F(b,0)=0$. Translation by two in direction 3 changes $u$ to $-u$, so $F(b,u)=u^2 G(b,u)$ with $G$ analytic. At $b=0$ the two low phases both equal $f(0,d)$ by the pair calculation. Therefore $G(0,0)=3/4$. Shrink the ball and amplitude interval so $G>0$ throughout. For $u\ne0$ both low eigenvalues cannot equal $-1$ simultaneously. The adjoint block has the same nullity and the negative charge is related by spin reality and complex conjugation. The full nullity is at most four. Fix a small closed $\alpha$-ball first, then a nonzero $u$ small enough to keep its boundary invertible during the deformation from zero amplitude. Compactness now gives a strictly positive minimum of $\sigma_5$ on the ball at this fixed $u$.

## Persistence under general link perturbations

On the eight-slot cluster the Cayley transform $D(1-D)^{-1}$ is skew-Hermitian and reverses chirality. The inverse here is only on the cluster, which stays below one. Both chiral subspaces have dimension four. Use smooth frames obtained by projecting the flat frames and applying the inverse square root of their Gram matrices. This works over the whole small ball and the deformation, since the full cluster projection remains close to the flat one. The lower-left chiral block is invertible exactly when $D$ is.

At $u=0$ its boundary polar map in these frames is the direct sum of
$$
 i\big(\sin\alpha_4\,1+i\boldsymbol\sigma\cdot\sin b\big)/|\sin\alpha|
 \quad\text{and its negative}.
$$
With $w=-1+\sum_{j=1}^4(1-\cos\alpha_j)$, the scalar denominator of the Cayley symbol before taking its polar part is $\sqrt{w^2+|\sin\alpha|^2}-w>0$. Replacing each sine by its argument gives a nonvanishing homotopy on the small sphere. After a constant phase the first map parametrizes the unit quaternions once. For completeness, the closed three-form $\operatorname{tr}\big((g^{-1}dg)^{\wedge 3}\big)/(24\pi^2)$ restricts to the invariant volume form on $SU(2)$ up to orientation and normalization. Its numerator at the three orthonormal generators $i\sigma_j$ has magnitude $12$, and the unit sphere has volume $2\pi^2$. Closedness follows from the Maurer–Cartan identity and vanishing of the trace of the fourth wedge power by cyclicity. The trace adds across blocks and a constant minus leaves the form unchanged. Its boundary integral for the direct sum therefore has magnitude two. It persists during the deformation. An invertible extension would extend the polar map over the ball and force integral zero by Stokes.

In product exponential coordinates with the compensated flat field as origin, the helical family is affine in $\alpha$ since all its links are diagonal. Complete its four independent linear directions by a real complementary subspace with coordinates $y$. Take a small closed transverse ball of positive volume. By shrinking it, retain the positive collar, separated eight-slot cluster, fifth gap and invertible boundary uniformly, now also for non-Abelian fields. The smooth Haar Jacobian has a positive lower bound. The same homotopy along $y$ gives a zero for every such slice.

Choose $\delta$ below the common fifth gap and let $L>0$ bound the Lipschitz constant of $s$ in $\alpha$, using the operator norm derivative of $D$ and singular-value perturbation. From a slice zero to the boundary there is a point of height $r/2$ for all sufficiently small $r$. The boundary gap puts the ball of radius $r/(8L)$ about that point inside the slice, and this ball lies in the punctured shell. Its four-volume is a fixed positive multiple of $r^4$. Fubini applies to the shell itself without selecting a measurable center. On it exactly four slots have height $s$, the spectator product is bounded below by a positive constant at fixed $N$, and the vacuum has the further factor $s^2$. This proves (A). Summing disjoint shells with radii decreasing by four proves both moment divergences. This argument uses neither a lattice index comparison for smooth backgrounds nor any assertion about terminal block detection.
