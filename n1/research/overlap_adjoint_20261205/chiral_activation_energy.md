# Wilson action cost of a detected chiral sector

Issue #305, adjoint overlap C14. Li Botao (operator), OpenAI Codex (derivation). Main input `0af958e29b4e44f5f0eec24c434706864b44e8c8`. Let $E=S_W/4$ be the sum of fundamental plaquette deficits $1-\operatorname{Tr}(U_\square)/2$. For every supported field of the original thermal lattice, with overlap index $\nu=-\operatorname{Tr}\operatorname{sign}(H)/2$,
$$
 |\nu|\ \le\ 2352\sqrt2\, E.                                           \tag{1}
$$
For the actual periods $N=32b$ the stronger constant is $128/\pi$ in place of $2352\sqrt2$. Both estimates include flat holonomies.

### Spin cancellation in the sign resolvent

Write $T_i$ for the four adjoint forward shifts with the thermal seam, $\mathrm{diff}_i=(T_i-T_i^*)/2$, $\mathrm{lap}_i=1-(T_i+T_i^*)/2$, and $S=-1+\sum_{i\ {\rm directions}}\mathrm{lap}_i$. The [November Wilson stencil](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L48) has $H=\mathrm{chir}\,H_0$ with $H_0=S+\sum_{i\ {\rm directions}}\gamma_i\mathrm{diff}_i$. The spin-independent part $K$ and spin-dependent remainder of its square are exactly
$$
\begin{aligned}
 K&=S^2-\sum_{i\ {\rm directions}}\mathrm{diff}_i^2,\\
 H^2-K&=\sum_{i\ {\rm directions}}\gamma_i[S,\mathrm{diff}_i]
   -\sum_{i<j\ {\rm direction\ pairs}}\gamma_i\gamma_j
                                  [\mathrm{diff}_i,\mathrm{diff}_j].
\end{aligned}
$$
This follows by multiplying $H_0^*H_0$. The normalized partial trace over spin of $H^2$ equals $K$ tensored trivially with spin on reextension. The support gap $H^2\ge1/2$ consequently gives $K\ge1/2$. The donor bound is $\|H\|\le7$.

For $t\ge0$ put $R=(H^2+t^2)^{-1}$, $R_0=(K+t^2)^{-1}$. Iterating the resolvent identity gives
$$
 R=R_0-R_0(H^2-K)R_0+R_0(H^2-K)R(H^2-K)R_0 .
$$
The spin trace of $\mathrm{chir}$ times fewer than four Clifford generators is zero, including repeated generators by the Clifford relation. Therefore in $\operatorname{Tr}(H R)$ both of the first two terms vanish, since $R_0$ acts trivially on spin and $H_0$ has Clifford degree at most one. The remaining trace has absolute value at most $7(1/2+t^2)^{-3}\|H^2-K\|_{\rm HS}^2$, by Hilbert–Schmidt Cauchy–Schwarz and the two resolvent norms.

Let $E_{ij}$ be the sum of the deficits in orientation $ij$, counted once. Each of the four signed commutators $[T_i^{\pm1},T_j^{\pm1}]$ satisfies
$$
 \|[T_i^{\pm1},T_j^{\pm1}]\|_{\rm HS}^2
 =\sum_{p\ {\rm faces\ of\ orientation}\ ij}8\sin^2\theta_p\le16 E_{ij}
$$
on color and sites, where the two fundamental eigenvalues are $e^{\pm i\theta_p}$. The two paths have the same spin-seam sign and differ by a translated possibly inverted plaquette up to unitary transports. At each site the nontrivial adjoint eigenvalues are $e^{\pm2i\theta_p}$. Each commutator $[\mathrm{lap}_j,\mathrm{diff}_i]$ or $[\mathrm{diff}_i,\mathrm{diff}_j]$ is a sum of these four signed terms with absolute coefficient $1/4$. The same-axis term vanishes. Three terms enter $[S,\mathrm{diff}_i]$, giving
$$
 \sum_{i\ {\rm directions}}\|[S,\mathrm{diff}_i]\|_{\rm HS}^2
 \le96 E,\qquad
 \sum_{i<j\ {\rm direction\ pairs}}\|[\mathrm{diff}_i,\mathrm{diff}_j]\|_{\rm HS}^2
 \le16 E.
$$
The distinct spin matrices in the two sums in $H^2-K$ are mutually orthogonal in the Hilbert–Schmidt inner product, each with squared norm four. Thus $\|H^2-K\|_{\rm HS}^2\le448E$. The integral of the sign resolvent in the index has prefactor $1/\pi$ in absolute value. Since $\int_0^\infty(1/2+t^2)^{-3}\,dt=3\pi\sqrt2/4$, multiplication by $7\cdot448$ proves (1).

When every period is at least three, the four displacements $\pm e_i\pm e_j$ of a signed direction pair are distinct on the torus. The block matrices of the four shift commutators consequently have disjoint site supports. Different $j$ at fixed $i$ also have disjoint displacements. The squared coefficient of each commutator is $1/16$, so a single orientation contributes exactly $2\sum_{p\ {\rm in}\ ij}\sin^2\theta_p$ to each of the two single-gamma coefficient norms squared and to its one two-gamma coefficient norm squared. Spin orthogonality gives
$$
 \|H^2-K\|_{\rm HS}^2=24\sum_{p\ {\rm faces}}\sin^2\theta_p\le48E .
$$
Use instead the ordered resolvent expansion $R=R_0-R_0(H^2-K)R_0+R(H^2-K)R_0(H^2-K)R_0$, obtained by substituting the right resolvent identity twice. The same spin cancellations apply. The first two factors in the trace of the remainder now form $HR$, whose norm is at most $(1/2+t^2)^{-1/2}$ by scalar spectral calculus. The trace costs at most $48E(1/2+t^2)^{-5/2}$. Its scalar integral is $8/3$, giving $|\nu|\le128E/\pi$ throughout the actual family. This sharpening uses the independent reviewer's displacement and resolvent observations.

### Upper energy of smooth detected fields

Fix a positive $k$ from [the full chiral saturation theorem](full_chiral_saturation.md), a chirality and any $\epsilon>0$. Its canonical source can be made to detect every mode on a smooth field whose lattice action satisfies $E\le 2\pi^2 k+\epsilon$ eventually. In fact for fixed smooth transports the Riemann limit of this Wilson energy is $\tfrac14\int-\operatorname{Tr}(F\wedge * F)$, with the trace in the original fundamental representation. Each face log equals $F_{ij}/N^2+O(N^{-3})$ in its smooth frame and each fundamental deficit starts at $-\operatorname{Tr} F_{ij}^2/(4N^4)$. On a bundle of absolute second Chern number $k$, this integral is $2\pi^2k$ plus one half of the squared $L^2$ norm of the unwanted duality component of $F$, in the inner product $-\operatorname{Tr}$. This follows by resolving $F$ into its Hodge components and using $|\int\operatorname{Tr}(F\wedge F)|=8\pi^2 k$.

In the disjoint BPST construction this unwanted component has norm at most $C_k\rho^2$ in $L^\infty$, so fix $\rho$ small enough for the original energy excess and chirality gap. After choosing the finite transfer grid and longitudinal bump length $\tau$ to ensure the detection margin, the edge perturbation on each tube can be taken of the form $a=f\,dx_i$ along that edge direction. In a smooth fixed tube chart its support has volume at most $C\tau\delta^3$ and $|f|\le C/\tau$. A fixed transverse bump scaled to radius $\delta$ gives transverse derivatives at most $C_\tau/\delta$, including derivatives of the chosen frame. The longitudinal derivative vanishes from $da$ because it multiplies $dx_i\wedge dx_i$; $a\wedge a=0$. Hence
$$
 \|F(A+a)-F(A)\|_2\le C_{k,L,\tau}(\delta^{1/2}+\delta^{3/2})
$$
after summing over the finitely many disjoint tubes, since the commutator with the fixed connection has $L^2$ norm at most $C_{k,L,\tau}\delta^{3/2}$. All constants here are fixed before narrowing the tubes. This also shrinks the $L^4$ connection perturbation and meets the spectral and path conditions in the detection theorem. Choosing $\delta$ sufficiently small gives energy excess strictly below $\epsilon$, and smooth lattice convergence gives the assertion.

### Ordered weak-coupling exponent

For sufficiently large fixed $N$, denote by $E_{N,k}$ the infimum of $E$ where the coefficient $B_k$ and all gauge collars are positive. The preceding construction makes this set nonempty. With $x_b=2/(b+1)$, at that fixed period the exact weak-coupling exponent obeys
$$
 \lim_{\beta\to\infty}-\beta^{-1}
 \log\frac{x_b^{2k}\int B_k\,d\mu_\beta}{Z_0(\beta)}
 =E_{N,k},\qquad
 \frac{\pi k}{32}\ \le\ \liminf_{j\to\infty}E_{32\cdot3^j,k}
 \ \le\ \limsup_{j\to\infty}E_{32\cdot3^j,k}
 \ \le\ 2\pi^2 k .
$$
Indeed after cancellation of $e^{6\beta V}$ each integral is a compact Haar integral of $e^{-\beta E}$ times a fixed nonnegative continuous density on the positive collar. Points approaching the infimum there have open neighborhoods with positive integrated density and energy at most $E_{N,k}+\eta$ for arbitrary $\eta>0$. The upper integral is bounded by its total density mass times $e^{-\beta E_{N,k}}$. In the vacuum the corresponding infimum is zero because identity links have positive thermal Pfaffian and positive collars. On $B_k>0$ the absolute index is $4k$, so the strengthened resolvent bound gives the lower bound already at every such period. The smooth detected trials give the upper limit for each $\epsilon>0$. These ordered limits coexist with the running-family zero rate per site in (1) of the saturation theorem. Determining the unscaled ratio at $\beta=4\log N/K_0$ requires an estimate with simultaneous control of volume and coupling.
