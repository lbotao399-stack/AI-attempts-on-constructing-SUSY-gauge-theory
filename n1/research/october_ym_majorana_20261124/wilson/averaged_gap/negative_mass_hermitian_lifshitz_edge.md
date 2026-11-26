# The Hermitian lower edge through the original signed mass cap

For $-1/2592\le m\le0$ write $g=3m/(1+m)$. Under the [original two-block measures at fixed finite stiffness](massless_hermitian_lifshitz_exponent.md), any thermodynamic weak limit $\mu_m$ of the expected normalized Hermitian spectral measures has lower support edge exactly $g$ and, for all sufficiently small $u>0$,
$$
c u^{-2}\log(1/u)
\le-\log\mu_m([g,g+u])
\le C u^{-2}\log(1/u).
$$
The constants and energy threshold can be chosen throughout the stated mass interval, with the positive complementary-comass weight normalized at the actual mass.

The same two-sided bounds hold for the mass in $[0,u]$ of any limiting singular-value measure of the shifted matrix $L_2(m)-gI$.

**Shift the joint form.** On any rectangular union of whole nine-cells, let $W$ be the internal fine Wilson half-gradient. The bounded cell variance for the original block gives $0\le\|x\|^2-\|Q_1x\|^2\le54W$. Completing the square in the mass-$m$ joint form gives
$$
\begin{aligned}
J_m(x,y)-g\|y\|^2
={}& W+(1+m)\|Q_1x-\sqrt3 y/(1+m)\|^2+\|Q_2y\|^2\\
 &+m(\|x\|^2-\|Q_1x\|^2).
\end{aligned}
$$
Thus the shifted form dominates the three terms on its first line with the coefficient of $W$ reduced to $1+54m\ge47/48$. Its upper bound uses the same first line, since $m\le0$. These bounds apply also after restoring all interrectangle fine bonds. Substituting $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ proves $\operatorname{Re}L_2\ge gI$.

**Upper count.** Use the same anchor tests, $h=256\sqrt u$ and $R=\lfloor u^{-1/2}/1024\rfloor$ as in the [massless comparison](massless_hermitian_lifshitz_exponent.md). The conditional Haar and finite-price estimates hold uniformly in the mass, by the identical per-link polynomial degrees. On a rectangle where at least half of the anchors are strong,
$$
u\|x\|^2\le (2592/256^2+650\cdot81/1024^2)W,
\quad
\|y\|^2\le\tfrac23(1+m)^2
\big[\|x\|^2+\|Q_1x-\sqrt3 y/(1+m)\|^2\big].
$$
For sufficiently small $u$, the shifted rectangle form therefore strictly exceeds $u\|y\|^2$ if $y\ne0$. Set $y=0$ on every exceptional rectangle, where the shifted form is nonnegative. Restoring the missing fine bonds and taking the actual first Schur lift gives the same rank estimate as before, now for $[g,g+u]$.

**Lower count.** On the [periodic reference cover](wilson_rare_support_review.md#two-deterministic-periodic-test-pairs) use the constant charged intermediate section $y$, its reference $Q_2y=0$, and $x=\sqrt3 Q_1^\dagger y/(1+m)$. The constant-section identities $Q_1Q_1^\dagger y=y$ and $D_W(0)x=0$ give the first Schur row exactly and make all three nonnegative terms in the shifted-form upper bound vanish. With the same nine-cell cutoff and adjoint link error $r$, the upper bound on the shifted trial form is $C(R^{-2}+r^2)\|y\|^2$ and the first residual $r_1$ has norm at most $C(R^{-1}+r)\|y\|$. Constants are uniform since $1/(1+m)\le2592/2591$. Disjoint halos preserve both estimates on the full trial span. The shifted joint form is nonnegative, its value at $(w,0)$ is bounded by $C\|w\|^2$, and $\|L_1^{-1}\|\le(1/54-1/2592)^{-1}$. Replacing $x$ by $x-L_1^{-1}r_1$ therefore bounds the exact shifted Hermitian Schur form by $C'(R^{-2}+r^2)\|y\|^2$. The cap insertion cost at $r=1/R$, the packing and the two weak-limit inequalities complete the proof. Positivity of this lower count for every small $u$ puts $g$ in the support.

**The shifted singular values.** The same Hermitian compression bounds the number of singular values of $L_2-gI$ at most $u$. For the converse use the [compact fine Weyl trial](massless_singular_lifshitz_exponent.md) with $h=1/R$, scalar amplitude $\phi$, unit spinor $\xi$ and charged Abelian connection $A$. At one fine site let $v\in\{-1,0,1\}^4$ denote its integer offset from the first-block center. On these 81 offsets use a flat three-periodic fine lattice and let $P$ be averaging over its 81 sites. For each direction $\mu$ take the unique mean-zero spinor $C_\mu(v)$ solving
$$
[D_W^{\rm per}(0)+m(I-P)]C_\mu(v)=-m v_\mu\xi .
$$
Here $D_W^{\rm per}(0)$ is the original flat Wilson stencil on this periodic fiber. The right side has zero average. Every nonconstant Fourier wave has a component of momentum $\pm2\pi/3$, so its real Wilson symbol is at least $3/2$. The inverse on mean-zero fields has norm at most $(3/2-1/2592)^{-1}$, and all $C_\mu$ are bounded uniformly in $m$.

Write $x_0(t)=\phi(t)\xi$ on the chosen charged line. Use the corrected trial
$$
x(t)=x_0(t)+h\sum_{\substack{0\le\mu\le3\\\mathrm{coordinate\ directions}}}
C_\mu(v)\nabla_\mu\phi(t),
\qquad y=(1+m)Q_1x_0/\sqrt3.
$$
The derivative $\nabla_\mu\phi$ is extended by zero outside the unit ball; inside it is bounded by $C\max(1-|t|^2,0)^5$. The intermediate trial retains the single spin and color line, hence the cellwise pure-gauge phases of the massless construction give $\|Q_2^\dagger Q_2 y\|\le CR^2h^3$ and $\|y\|\ge cR^2$ uniformly.

On an interior fine cell, transporting $\phi$ along any bounded number of stencil edges gives its value at the starting site plus $h$ times the net displacement in lattice units contracted with its covariant derivative, with remainder $O(h^2)$. This follows by successively applying the one-dimensional transported Taylor formula; all mixed second covariant derivatives of $\phi$ are bounded by $C(1-|t|^2)^4$ there. For $Q_1^\dagger Q_1$ the paths go through the center and terminate uniformly at the 81 fine offsets. Their net displacement averaged over endpoints is $-v$. Thus, at the starting site,
$$
(I-Q_1^\dagger Q_1)x_0
=h\sum_{\mu\;\mathrm{directions}}v_\mu\xi\,\nabla_\mu\phi+O(h^2).
$$
For the correction $x-x_0$ each transported $\nabla_\mu\phi$ changes by $O(h)$ over a stencil path. Consequently $Q_1(x-x_0)=O(h^2)$ per intermediate site by the zero mean of every $C_\mu$. Likewise, applying $D_W(0)+m(I-Q_1^\dagger Q_1)$ to $x-x_0$ gives the displayed periodic operator applied to $C_\mu$ times $h\nabla_\mu\phi$, summed over directions, with remainder $O(h^2)$ per fine site. These expansions hold wherever the enlarged stencil has $1-|t|^2>\sqrt h$. In the other stencils touching the ball, all $x_0$ entries are $O(h^3)$ and all correction entries are $O(h^{7/2})$ by bounded stencil range. The pointwise residual bounds consequently hold there by unitarity alone. Using the corrector equation and the [massless Dirac cancellation](massless_singular_lifshitz_exponent.md) gives
$$
\big\|[D_W(0)+m(I-Q_1^\dagger Q_1)]x\big\|+
\|Q_1(x-x_0)\|\le C R^2 h^2 .
$$
The original first joint row equals this fine operator on $x$ plus $(1+m)Q_1^\dagger Q_1(x-x_0)$. The shifted second row is $-\sqrt3Q_1(x-x_0)+Q_2^\dagger Q_2y$, because $3-g=3/(1+m)$. Each is bounded by $Ch^2\|y\|$. Keeping this trial fixed under link perturbations of tolerance $h^2$, taking disjoint supports and applying the exact Schur residual identity give the full lower singular-value count as in the massless theorem. For $m<0$ the shift $g$ is negative; these singular values probe $L_2-gI$.

[Independent AI scope review](october_terminal_deletion_review.md)
