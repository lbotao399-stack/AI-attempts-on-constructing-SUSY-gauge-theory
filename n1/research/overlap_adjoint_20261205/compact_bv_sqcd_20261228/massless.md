# A zero bare mass alternative for charged matter

There is a way to keep the D potential, the scalar kinetic term and zero bare masses. It changes the large-field Yukawa vertex. We give the moment range, the cost in the cutoff and a sharp one-flavor check. See [the escape theorem](flat_directions.md) for why the distinction is essential.

Use (1)–(9) of [the regulator](regulator.md), $t=0$, $\mathcal W=0$, replacing only $Y^\pm$ in (8) by
$$
               Y^\pm_x (1+s\|\phi_x\|^2)^{-1/2},\qquad s>0 .                    \tag{1}
$$
This choice follows the footnote after (5.4) of [Lüscher, hep-lat/9802011, p. 6](https://arxiv.org/pdf/hep-lat/9802011#page=7). Our integrability argument uses compact gauge fluctuations. The footnote alone supplies no such result. Equation (1) is local, preserves (9)–(10) and leaves the first Yukawa coefficient at zero unchanged. At bounded smooth physical scalar field $\phi_{\rm lat}=a\phi_{\rm phys}$ and fixed $s$, the relative change is bounded by $s a^2\|\phi_{\rm phys}\|^2/2$. That observation does not establish universality.

## 1. A moment theorem

Suppose the Lie algebra acts without a common fixed vector on the scalar space. Set
$$
 k_0=\min_{\|v\|=1}\dim_{\mathbb R}\{Xv:X\in\mathfrak g\}>0,\qquad
 m=3V+1 .
$$
The scalar space has real dimension $2n$. Then at zero scalar mass, for **every** fixed fermion coefficient, all scalar moments of total degree
$$
                        j< m k_0-2n                                                      \tag{2}
$$
are absolutely integrable. This includes arbitrary fixed continuous link factors, each fermionic insertion order and all zero-mode sectors. Coefficients that themselves grow in the scalars count toward $j$. If the right side is positive, the integrated denominator is nonzero for all sufficiently large $s$ and for every $s>0$ outside a discrete set. The choice can be made simultaneously off a countable exceptional set for any countable sequence satisfying this condition.

For a fundamental pair of $SU(N_c)$, or any positive number of copies, $k_0=2N_c-1$. Every nonzero configuration of colors at one site projects onto a nonzero defining vector or its dual. Its orbit has at least the dimension of that vector's sphere, and equality holds on a single vector. Thus (2) reads $j<(3V+1)(2N_c-1)-4N_c N_f$. For each fixed degree the hypothesis holds eventually on an increasing sequence of lattices. The theorem is intentionally degree dependent.

**Proof.** For the real orthogonal action on $\mathbb R^{2n}$ one has
$$
 \int_G e^{-\|x-g y\|^2}\,dg
 \le C (1+\|y\|)^{-k_0}\exp[-(\|x\|-\|y\|)^2/2] .                              \tag{3}
$$
For $\|y\|\ge1$ take $v=y/\|y\|$. At each $(g,v)$ choose $k_0$ group coordinates and $k_0$ Euclidean output components of $gv$ with a nonsingular minor. By the inverse function theorem with parameters, on a smaller product chart those projected components give coordinates in those group directions with uniformly bounded inverse Jacobian. A finite cover of $G\times S^{2n-1}$ suffices. Use half the Gaussian on the radial difference, the other half on these projected components. Extending the projected integral to $\mathbb R^{k_0}$ gives the power of $\|y\|$. Small $\|y\|$ costs only a constant. This argument includes larger stabilizers. The rank need not be locally constant.

In the absolute estimate use compact bounds for the gauge weight and drop the nonnegative D potential. The full fermion matrix has norm bounded at fixed $s$ uniformly in all scalar values by (1) and (3) of the regulator. Every minor and source coefficient is thus bounded at fixed volume. Choose a spanning tree and parallel transport all scalars to the root along it. Conditional on the tree links, this preserves their Lebesgue measures and translates the other independent Haar variables on both sides. The tree energy becomes $\sum_{\rm tree}\|\delta_e\|^2$ for vector increments $\delta_e$. The change from transported sites to root $z$ and increments is triangular with Jacobian one. The $4V-(V-1)=m$ remaining bonds give (3) independently. At every site
$$
 1+\|z\|\le (1+\|\phi_x\|)(1+\textstyle\sum_{\rm tree}\|\delta_e\|).
$$
Consequently the integral is bounded by a constant times
$$
 \int d^{2n}z\,(1+\|z\|)^{j-mk_0}
 \int \prod_e d^{2n}\delta_e\,e^{-\sum_e\|\delta_e\|^2}
                         (1+\textstyle\sum_e\|\delta_e\|)^{j+mk_0} .
$$
The second integral uses tree edges only. The first is finite by (2). Site scalar integration by parts follows for every required integrable row by inserting a smooth radial cutoff at $B$, with cutoff derivative bounded by $C/B$, and sending $B$ to infinity. Apply (2) to the degrees of the differentiated terms as well.

For holomorphy use the same analytic square root for **both** chiral blocks at $\operatorname{Re}s>0$, continuing the real-$s$ formula. Absolute bounds on compact subsets follow from the same proof. As $s\to+\infty$ the Yukawa matrix tends uniformly to zero. At zero Yukawa the remaining integrand is nonnegative by (4) of the regulator and strictly positive around flat links and zero scalars. Its integral is positive. This proves the claims about zeros. $\square$

## 2. Sharp comparison at one flavor

For the one-flavor groups of [the signed theorem](flat_directions.md#2-the-actual-signed-leading-term-for-one-flavor), absolute moments of $R$ in the vacuum are finite **precisely** for
$$
                                 j<4kV-2 .                                      \tag{4}
$$
For fixed $s>0$ the matrix is bounded and has a limit on the rescaled angular tube. Omitting the Pfaffian growth $R^{4kV}$ in that proof gives the upper bound by $R^{1-4kV+j}$. To prove sharpness it is enough to find a positive-measure part of the limiting tube on which the limiting Pfaffian is nonzero. At residual links one, constant phase and the unit vector $v$, the Yukawa coefficient tends to the constant $y_+/\sqrt{s}$. Perform a real singular value decomposition of $X\mapsto Xv$. Each nonzero singular value pairs two free Majorana species by an off-diagonal chiral mass and its conjugate. An orthogonal sum/difference transformation diagonalizes the two-species matrix to opposite complex masses. All remaining species are free.

Here are details excluding a cancellation even at special $s$. For a free mode, write $D(p)=\tfrac12(1+u+i\gamma\cdot h)$, $u^2+|h|^2=1$, $|h|>0$. In the variables $(\eta,L)$ the block before the charge matrix is
$$
 \begin{pmatrix}D-1&1\\1&-1+M\end{pmatrix},
 \qquad M=cP_++\bar c P_- .
$$
Eliminate $D-1$, invertible on this flat antiperiodic lattice. The remaining matrix is $D/(1-D)+M=i\gamma\cdot h/(1-u)+M$. Its adjoint times itself is $(|h|^2/(1-u)^2+|c|^2)I$ since the gamma matrices exchange the chiralities. This is strictly positive for either complex mass, and proves the desired nonvanishing. The property is open in the residual links and phases. The angular lower bound then proves divergence at and above the threshold, logarithmic at equality. This use of a free inverse is confined to establishing nonvanishing at a single test field.

A fixed $s$ therefore controls far more moments than a bounded-field argument alone would suggest, but it does not give all scalar moments on a single finite lattice. The Gaussian lift in [the original model](regulator.md#4-normalization-with-interacting-squarks) gives every degree.

## 3. A massless bare action with every polynomial moment

If all moments are required at every cutoff, one can keep (8) **undamped** and instead add
$$
                         u\sum_x(\phi_x^\dagger\phi_x)^3,\qquad u>0
$$
to (7) at $t=0$. This is an explicitly different, stable bare action. It preserves the gauge and R identities, including the Jacobian. Its scalar force is $3u\|\phi\|^4\phi$ in the $\bar\phi$ derivative, which must be retained in the SUSY breaking. Every moment is now finite even for gauge singlets. Holomorphy holds in $\operatorname{Re}u>0$. Rescale $\phi=u^{-1/6}z$. For $\mathcal W=0$, $u^{nV/3} Z(u)$ tends to the positive decoupled partition function times $\int e^{-\sum_x\|z_x\|^6}d^{2nV}z/\pi^{nV}$ by dominated convergence. Thus one can choose a fixed positive $u$ off a countable exceptional set for any countable family of lattices and couplings. For smooth classical scalars in four dimensions the coefficient in physical units is $u a^2$. The induced relevant and marginal couplings, in particular the renormalized scalar mass, still have to be matched.

The three scalar prescriptions answer different finite questions. None supplies the physical low-energy bound, reflection positivity or a common supersymmetric continuum trajectory.
