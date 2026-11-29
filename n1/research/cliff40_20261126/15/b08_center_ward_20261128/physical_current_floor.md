# The complete separated current at the physical coupling

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149). In the original thermal Wilson–Majorana trace let $c_2(t)$ denote the full current selfcorrelation at separation $t=N/3$. Write $V=N^3$ for the spatial volume in this calculation. For $3\mid N$, $N\ge36$, $\beta\ge1$ and $|m|\le1/2592$, the one-link Wilson integral $\lambda_0=\int e^{-\beta(1-\operatorname{tr}U/2)}dU$ gives
$$
 c_2(t)\ge V^{-1}e^{-740NV}\lambda_0^{15(N-3)},\qquad
 \frac{\beta^{-3/2}}{24\sqrt e}\le\lambda_0\le \beta^{-3/2}.
$$
The same inequality holds at the other separated times of the original transfer dictionary. In particular $\liminf N^{-4}\log\inf_m c_2(t)\ge-740$ for each fixed $K_0>0$ on $\beta=4\log N/K_0$. This lower bound uses the entire signed gauge integral on the whole mass cap.

For the original positive transfer $T$, let $S=\sum_{\alpha\,{\rm outputs}}\|T_{\chi_\alpha}\|_2^2$ be the sum of squared Hilbert–Schmidt norms on the physical space. Let $M$ be the same sum with $T^{-1/2}$ on the left of each marked operator. The coherent adjoint gives the same $M$ on the right. The original bilateral inequality is $VZ_Nc_2(t)\ge S^{N-3}/M^{N-4}$. The full-density estimates, with the physical gauge projection inserted once under each trace, give
$$
 S\ge e^{-500V}\lambda_0^{12V+12},\qquad
 M\le e^{200V}\lambda_0^{9V-3},\qquad
 Z_N\le 2^{6V} e^{40NV}\lambda_0^{3NV-3}.
$$
The exponent left after division is
$$
 (12V+12)(N-3)-(9V-3)(N-4)-(3NV-3)=15(N-3).
$$
The lower estimate uses a physical filled-state test with one additional factor of the square root of the spatial Wilson weight. The three-slice scalar integral then contains $8V+1$ independent link balls after fixing a middle spanning tree. The upper estimates integrate $2V-2$ spatial plaquettes successively, including both wrap seams, and retain the additional $V-1$ factors from averaging vertex rotations. [Original bilateral inequality](../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md) · [Full derivation with independent checks and contributions](reviews/physical_current_floor.md) · [Exact torus elimination](reviews/check_physical_current_floor.py)

## Magnetic clover at a cut of the original current column

In the original potential-centered representation let the expectation of a positive spatial multiplication be its quadratic form in all four columns $T^{(t-2)/2}T_{\chi_\alpha}T^{(N-t-2)/2}$, summed and divided by $VZ_Nc_2(t)$. These positive weights give a probability on the spatial links. For any spatial plane $(i,k)$, let $F_{ik}^j(x)$ be its complete four-leaf clover at $x$ in the original color generators $-i\sigma_j/2$, with the color norm from their Euclidean coefficient space. Uniformly on the mass cap, at all sufficiently large cutoffs on the fixed running family there are constants $0<c<C<\infty$ such that
$$
 \frac c\beta\le
 \mathbb E\sum_{j\,{\rm colors}} |F_{ik}^j(x)|^2
 \le \frac C\beta .                                                       \tag{1}
$$
Indeed, for every prescribed $d>0$ there are fixed $b>0$ and $B<\infty$ such that the spatial average of the squared clover in (1) lies between $b/\beta$ and $B/\beta$ outside an event of probability at most $2e^{-dV}$. The state is invariant under spatial translations, cubic rotations and local gauge rotations. The color vector has zero mean, so (1) bounds the trace of its covariance at the cut. This is a magnetic observable inside the full propagated selfcorrelation. The independently integrated mixed terms in the Ward mass require their own bounds.

To prove the upper tail take $C_T=e^{40V}\lambda_0^{3V}$, the upper bound for $\|T\|$. With $\lambda_r$ the positive transfer eigenvalues put $Y_r=\log(C_T/\lambda_r)$. In the symmetric spectral probability obtained by normalizing all squared matrix elements of the full marks by $S$,
$$
 \mathbb E e^{Y_r}=C_T M/S\le e^{740V}\lambda_0^{-15}.
$$
Propagation multiplies that joint measure by $e^{-aY_r-b'Y_s}$ and normalizes it, where $a=t-2$, $b'=N-t-2$. Jensen gives $-\log\mathbb E e^{-aY_r-b'Y_s}\le(a+b')(740V+15\log(1/\lambda_0))$. Removing the left exponential in the numerator and using $Y_s\ge0$ then bounds the propagated expectation of $e^{aY_r}$. For $0\le s'\le1$, Hölder thus gives
$$
 \log\mathbb E_{\rm prop} e^{s'Y_r}
 \le s'\frac{N-4}{t-2}\big[740V+15\log(1/\lambda_0)\big].
                                                                    \tag{2}
$$
Here $(N-4)/(t-2)\le16/5$. In the potential-centered representation $T\le C_T v$ with $v$ the spatial Wilson factor. Inversion and operator monotonicity of powers $0\le s'\le1$ bound the expectation of $v^{-s'}$ by (2) after exponentiation. Positive regularization gives the inverse-form interpretation. Taking $s'=1$ proves the upper exponential tail for the total spatial plaquette price. In the four-leaf definition $F_{ik}^{\dagger}F_{ik}\le\frac12\sum_{p\,{\rm leaves}}(1-\operatorname{tr}U_p/2)I$, and $F_{ik}^{\dagger}F_{ik}=\frac14\sum_{j\,{\rm colors}}|F_{ik}^j|^2 I$. Each spatial plaquette in the given orientation is a leaf at four sites. These identities also give the expectation upper bound by differentiating (2) at zero. [Original clover inequality](../b08_complete_current_energy_20261128/acceptance/complete_current_curvature_bound.md)

For the lower tail let $E$ be the set where $\beta\sum_{x\,{\rm spatial\ sites}}\sum_{j\,{\rm colors}}|F_{12}^j(x)|^2\le bV$. For any propagated column $W$, the factorization $1_E W=1_E T^{1/2}T^{-1/2}W$ and (2) at $s'=1$ give
$$
 \Pr_{\rm prop}(E)\le
 C_T^{-1}\|1_ET1_E\|
 \exp\!\left[\frac{16}{5}(740V+15\log(1/\lambda_0))\right].
$$
The potential-centered factorization $T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2}$ and $\|F_m^{\rm can}\|\le e^{40V}$ bound the norm on the right by $e^{40V}\|1_EK1_E\|$. The Schur test for the symmetric positive scalar kernel $K$ then bounds $C_T^{-1}\|1_ET1_E\|$ by the supremum, over a fixed preceding slice, of the probability of $E$ under the product of its normalized one-link Wilson transitions.

Select all $V/9$ spatial sites with the first two coordinates zero modulo three. Their planar clovers have pairwise disjoint edges. In each keep one private edge opposite its site and reveal all other edges. The selected leaf quaternion $q$ has density proportional to $e^{\beta n\cdot q}$ on the unit three-sphere for a fixed unit four-vector $n$. In the three imaginary coordinates choose a two-plane perpendicular to $n$. Its Haar projection is uniform on the unit disk: writing $(r\cos\phi,r\sin\phi,\sqrt{1-r^2}\cos\psi,\sqrt{1-r^2}\sin\psi)$ gives surface weight proportional to $r\,dr\,d\phi\,d\psi$. Conditional on the projected point, the remaining angle is uniform. The projected tilted density is at most
$$
 \frac{1}{\pi e^\beta\lambda_0}\frac1{2\pi}
 \int_{-\pi}^{\pi} e^{\beta\cos\psi}d\psi
 \le C\beta/\pi ,
$$
since the circular integral increases with its nonnegative stiffness, $1-\cos\psi\ge2\psi^2/\pi^2$ on this interval, and $\lambda_0\ge e^{-1/2}\beta^{-3/2}/24$. The fixed three other leaves translate the center of the test disk. The active leaf has coefficient $-1/2$ in its imaginary coordinates. The chance that the clover squared norm is at most $18b/\beta$ is therefore at most $C'b$, uniformly in every revealed field. On $E$ at least half the chosen sites pass that test. Independence gives the bound $2^{V/9}(C'b)^{V/18}$ for $C'b<1$. In (2), $\log(1/\lambda_0)/V\to0$ on the stated running family. For any $d$ choosing $b>0$ sufficiently small gives $\Pr_{\rm prop}(E)\le e^{-dV}$. Translation invariance applied to the complementary event proves the lower bound in (1). [Independent spectral and gauge-law review](reviews/current_slice_concentration.md)

The same argument controls all real linear combinations of the three oriented spatial planes on each field. Form the $3\times3$ Gram matrix whose entry at planes $i,k$ is the spatial average of the original color inner product $F_i(x)\cdot F_k(x)$, where the plane labels stand for $(2,3),(3,1),(1,2)$. For every fixed $d>0$, all its eigenvalues lie in $[b/\beta,B/\beta]$ except with probability at most $2e^{-dV}$ for suitable fixed $b,B>0$ at sufficiently large cutoff. For a unit real plane vector at least one component has magnitude at least $1/\sqrt3$. An outer edge of a chosen leaf in that plane appears in none of the other eleven based spatial leaves. With all three site coordinates zero modulo three the $V/27$ full clovers have disjoint edges. The active quaternion now has coefficient at least $1/(2\sqrt3)$ in absolute value. The preceding uniform disk estimate gives the same exponential small-ball bound at these sites for each fixed plane vector. The clover maps have uniformly bounded norms. A Euclidean net of mesh $c\sqrt{b/\beta}$ changes the root mean square by at most $\sqrt{b/\beta}$, and has at most $C(1+\sqrt{\beta/b})^3$ members. Absorb this factor into the exponential by starting with a larger prescribed rate. The trace of the Gram matrix is bounded by eight times the total spatial Wilson price divided by $V$. The upper tail above therefore controls its largest eigenvalue. In particular the ensemble covariance of the nine color and plane components is scalar by local adjoint gauge invariance and proper cubic symmetry, with all nine eigenvalues between positive constants times $1/\beta$.

The positive kinetic-centered form of the same full current gives
$$
 \frac{\sum_{\alpha\,{\rm outputs}}\|
    (K^{-1/2}U_eK^{1/2}-U_e)(W_\alpha\otimes I_2)\|_2^2}{2VZ_Nc_2(t)}
 \le \frac{5}{3\beta V}\frac{N-4}{t-2}
       \big[740V+15\log(1/\lambda_0)\big]+\frac4{\beta^2}
$$
for every spatial bond $e$. Here $W_\alpha$ is the entire propagated column after the common polar unitary, and $I_2$ retains the two fundamental components. The [one-bond form and spectral review](reviews/current_slice_concentration.md) apply the operator order $T/C_T\le K/\lambda_0^{3V}$ in this representation.

## Relative error in the full signed spacetime integral

Let $E$ be the sum of $1-\operatorname{tr}U_p/2$ on all spacetime plaquettes. For every fixed $d>0$ one can retain $b'N^4/\beta\le E\le B'N^4/\beta$ with fixed $0<b'<B'$: the absolute omitted integral of the original current cofactor is at most $e^{-dN^4}Z_Nc_2(t)$ for all sufficiently large cutoffs, uniformly throughout the cap. The signed integral on the retained set is therefore strictly positive. The pointwise absolute cofactor costs at most $e^{C N^4}$ and the physical partition is bounded below by $(1+m)^{6N^4}$ times the pure Wilson partition. The pure Wilson tree and independent-plaquette estimates give its logarithm as $-(9/2)N^4\log\beta+O(N^4)$, also after any fixed multiplicative change of stiffness, with a common limiting remainder bound. A tilt to $\beta/2$ suppresses the upper tail by $e^{-B'N^4/2}$. A tilt to $q\beta$, $q>1$, bounds the lower-tail upper rate by $C-(9/2)\log q+(q-1)b'$ in units of $N^4$, including the current floor. First choose $q$, then $b'$ and $B'$. [Signed integral and uniformity of the tilt constants](reviews/current_slice_concentration.md)

In the kinetic-centered representation the complete one-bond transport squared norm above also has a lower bound $c/\beta$. This holds for both fundamental link orientations and both signs of the half-conjugation. A fixed positive fraction of the representation labels is above $a\sqrt\beta$ with exponentially small spatial-volume exceptions. The centered one-link Wilson stiffness derivative has the same two-sided order. [Kinetic spectral projection and Bessel estimates](reviews/kinetic_lower_scale.md)

For the separately propagated purely magnetic mark the [transition-window proof](magnetic_spectral_window.md) gives the stronger lower bound $c\beta^{-1}N^{-C\min(t,N-t)}$ on the running family, with all spins and the original thermal partition.
