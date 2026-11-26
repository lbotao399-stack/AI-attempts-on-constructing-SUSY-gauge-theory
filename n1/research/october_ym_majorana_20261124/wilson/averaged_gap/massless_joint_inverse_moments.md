# Massless inverse moments of the second Wilson lift

Set the bare mass to zero on the cubic fine torus of side $N$ admitting both centered blocks. Integrate the final gauge field. Use the original fixed patches, branch hypotheses and first stiffness $z_1=b\beta$ of the [spectral count](logarithmic_joint_tail.md). The probability includes the Wilson and October factors and is normalized with any one nonzero [complementary Pfaffian comass](logarithmic_joint_sources.md) $F_k$, including the absolute joint body $F_0$. The estimates below are uniform in $k$.

At fixed sufficiently large $\beta$, the normalized expected counting measures of $L_2$'s singular values and of the eigenvalues of $\operatorname{Re}L_2$ converge in every fixed inverse moment along each weakly convergent subsequence as $N$ tends to infinity. At $\beta=4\log N/K$ with $K>0$ fixed, for every fixed $p>0$,
$$
\limsup_{N\to\infty}\mathbb E\|L_2^{-1}\|^p<\infty,\qquad
\limsup_{N\to\infty}\mathbb E\|(\operatorname{Re}L_2)^{-1}\|^p<\infty.
$$

**A low vector forces two nearly invariant plaquette rotations at every site.** Let $s$ denote either the least singular value of $L_2$ or the least eigenvalue of its Hermitian part. At mass zero the latter is nonnegative by the joint form. If $s\le u$, choose a unit intermediate spinor $y$ whose real quadratic form is at most $u$ (a least right singular vector also suffices). Set $x=\sqrt3\,L_1^{-1}Q_1^\dagger y$. By the first [Schur equation](rare_centers.md), the internal and intercell fine Wilson half-gradient $W$ and both penalties satisfy
$$
W+\|Q_1x-\sqrt3\,y\|^2+\|Q_2y\|^2
=\operatorname{Re}\langle y,L_2y\rangle\le u .
$$
The contraction $Q_1$ gives $\|x\|\ge\sqrt3-\sqrt u$. For $u\le1/(32N^5)$ some site has norm at least $N^{-2}$ since there are $N^4$ fine sites. Connect this site to any other by a simple path of length at most $4N$. Unitarity, including the thermal seam, bounds the absolute difference of the site norms by $\sqrt{4N\cdot 2W}\le1/(2N^2)$. Every fine site thus has norm at least $1/(2N^2)$.

At a chosen vertex use the forward plaquettes in the coordinate planes $01$ and $23$, and let $s_x$ be the least singular value of the stacked color maps $\operatorname{Ad}U_{01}-I$ and $\operatorname{Ad}U_{23}-I$ for their based holonomies. The thermal signs have trivial product around each plaquette. Telescoping either loop costs four times the sum of its four squared edge errors. The two loops have disjoint edges, so their squared residuals on the fine spinor at the vertex sum to at most $8W$. Tensoring either stacked map with the spin identity preserves its least singular value. In particular, $s_x\le 8N^2\sqrt u$ at every vertex.

**The two-plaquette Haar integral.** Write a Haar unit quaternion as $(q_0,v)$, where $v$ is its imaginary three-vector. A real unit color vector $e$ obeys $|(\operatorname{Ad}q-I)e|=2|v\times e|$. For the second quaternion write $w$ for its imaginary part. The two real stacked matrices admit a real minimizing vector. If $s_x\le h$ and $|v|\ge |w|$, orient the unit axis of $v$ to make an acute or right angle with the minimizing $e$. Its Euclidean distance to $e$ is at most $\sqrt2 h/(2|v|)$. Hence the length of the projection of $w$ perpendicular to this axis is at most $(1+\sqrt2)h/2$. The case $v=0$ has Haar measure zero. The projection onto any two coordinates of a uniform point on $S^3$ is uniform on the unit disk. Indeed in the two orthogonal coordinate planes the squared radius in the first plane is uniform on $[0,1]$ by the $S^3$ surface element, and its polar angle is uniform. Dropping the length ordering and then exchanging $v,w$, independent Haar quaternions therefore give
$$
\mathbb P_{\rm Haar}(s_x\le h)\le (1+\sqrt2)^2 h^2/2 .
$$
This uses the full plaquette holonomies. The [one-step mass calculation](../mass_root/mass_lower.md) uses the related axis projection in Gaussian variables.

**Comparison with the full two-block law.** Use the lower corners of $M=\lfloor N/2\rfloor^4$ disjoint fine cubes of side two sites. In each corner choose one fine link on each of the two plaquettes. With the other gauge links fixed, the $2M$ selected Haar links give independent Haar plaquette holonomies by invariance under fixed multiplications and inversion. The event that every selected corner has $s_x\le h$ consequently has conditional Haar probability at most $[(1+\sqrt2)^2h^2/2]^M$.

After integrating the second kernel, strip off the constant first-noise normalizations. The Wilson and summed first-kernel density is between $\exp[-12\beta N^4-8b\beta(N/3)^4]$ and one: the $6N^4$ plaquette prices and $4(N/3)^4$ noise prices are at most two each, and the genuine tag probabilities sum to one on each fine field. The exponent loss is at most $(972+8b)\beta M$, using $N^4\le81M$ for $N\ge3$.

At fixed exterior and intermediate links, the comass is the norm of a polynomial tensor of degree at most 48 in each selected fine quaternion. For each variable, its supremum is bounded by a fixed constant times its Haar integral, independent of the exterior, dimension and $k$. Indeed the [one-link interpolation](joint_pfaffian_boxes.md#an-explicit-haar-fraction) at radius $\pi/2$ bounds point evaluation at any center by $c_{48}(\pi/2)^{-1}$ times the full integral. Apply this to a norm-one linear functional attaining the tensor norm at that center. Iterating the evaluation bound in the $2M$ variables gives the corresponding power of this constant. Comparing the numerator and denominator before averaging the exterior, also on identically zero polynomial specializations, now gives a fixed $C_b\ge1$ such that
$$
\mathbb P(s\le u)\le [e^{C_b(1+\beta)}N^4u]^M,
\qquad 0<u\le 1/(32N^5).                                      \tag{1}
$$
The global Wilson and kernel price comparison uses the same normalized comass in both integrals. In particular, (1) excludes an atom at zero.

**Removing the finite-volume cutoff.** Write $u_*=e^{-2C_b(1+\beta)}/(32N^5)$, so the right side of (1) at $u_*$ is at most $[e^{-C_b(1+\beta)}/(32N)]^M$. For $M>p$, layer-cake integration of (1) yields
$$
p\int_0^{u_*} u^{-p-1}\mathbb P(s\le u)\,du
\le \frac{p}{M-p}u_*^{-p}
\left[\frac{e^{-C_b(1+\beta)}}{32N}\right]^M .                \tag{2}
$$
This tends to zero for each fixed $p>0$, both at fixed $\beta$ and at the specified logarithmic running.

Let $H_N(u)$ be the expected fraction of the corresponding spectrum in $[0,u]$. It is at most $\mathbb P(s\le u)$. The [density estimate](logarithmic_joint_tail.md) gives $H_N(u)\le\exp[-c_b\beta\min(u^{-2},N^4)]$ for sufficiently small $u$. On $[u_*,N^{-2}]$ its contribution to the layer-cake integral is at most $u_*^{-p}e^{-c_b\beta N^4}$. Above $N^{-2}$ it is dominated by $p u^{-p-1}e^{-c_b\beta/u^2}$. Thus for fixed $\beta$ the clipping error for inverse moments goes to zero uniformly in the limit as $N\to\infty$ and the clipping threshold tends to infinity. Testing a weakly convergent subsequence by the bounded continuous function $\min(s^{-p},T)$, extended by $T$ at zero, then sending $T$ to infinity proves the first assertion for both measures.

For the least value use $\mathbb P(s\le u)\le 972(N/9)^4 H_N(u)$, since a single such value contributes one to the unnormalized count. On $[u_*,N^{-2}]$ the extra volume factor still gives a vanishing integral. On $[N^{-2},u_0]$ take $u_0$ small enough that $2c_b/(K u_0^2)>4$ and the density estimate holds. At $\beta=4\log N/K$, half of $c_b\beta/u^2$ then absorbs $N^4$ and the other half gives an integrable bound $C p u^{-p-1}e^{-c_b\beta_0/(2u^2)}$, with $\beta_0$ the lower stiffness threshold. The contribution above $u_0$ is bounded by $u_0^{-p}$. Together with (2) this proves both operator inverse bounds for each fixed $p$ once $N$ is sufficiently large. The proofs use the exact zero bare mass in the positive fine energy identity.

[Independent AI scope review](zero_mass_inverse_second_review.md)
