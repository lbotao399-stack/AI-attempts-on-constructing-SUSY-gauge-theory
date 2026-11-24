# The weak-coupling power of every fixed connected native coefficient

Human operator Li Botao. Analytic calculation by OpenAI Codex. Both native first-block fibers of [the complete quartic proof](full_native_first_quartic.md), in its original normalizations. The argument also applies on the [intrinsic-curvature fibers](intrinsic_coarse_curvature.md) once the same hybrid sensitivities and actual one-site tails have been established there.

For each fixed integer \(n\ge2\), [the degree-\(2n\) rooted bound](fixed_degree_connected_native.md) strengthens to
$$
 \sup_{i_1}\sum_{i_2,\ldots,i_{2n}\;\mathrm{retained\ coordinates}}
 e^{\theta_n\operatorname{tree}(i_1,\ldots,i_{2n})}
 \left|\left[-\log\frac{Z(U,\chi)}{Z(U,0)}\right]_{i_1\cdots i_{2n}}\right|
 \le C_n g^n.                                                     \tag{1}
$$
The exponent and constant may depend on the degree. They are independent of the common admissible coupling, periods and prescribed coarse background on the indicated charts. The estimate concerns the expectation with the full lifted density, before integrating retained generators.

**Uniform moments on every hybrid.** Write \(f_j=(CD)_{x_jy_j}\) for a specified component of the \(j\)-th paired retained entry, \(d_j=d(x_j,y_j)\), and \(h_j=f_j-\mathbb E f_j\). For the two native replicas \(\phi,\psi\), the single-site tail (5) of the quartic proof extends, with new constants, to
$$
 \Pr(|\phi_i|>u)\le 6e^{-c u^2}\qquad(u\ge0).
$$
In fact the existing bound applies up to \(c_3/g\), and \(|\phi_i|\le C_*/g\) deterministically. For \(c_3/g<u\le C_*/g\) the tail at \(c_3/g\) suffices after multiplying its exponent coefficient by \(\min(1,c_3^2/C_*^2)\). Thus \(\||\phi_i|\|_{L^p}\le C\sqrt p\) for every real \(p\ge1\), directly by integration. For any coordinatewise swap or convex interpolation of the two replicas, denoted by \(v\), put
$$
 Y_x=\sum_{i\;\mathrm{free\ links}}
 e^{-\lambda'd(x,i)/2}
 (|\phi_i|+|\psi_i|+\mathbb E|\phi_i|).
$$
Minkowski's inequality and the exponential spatial sum give \(\|Y_x\|_{L^p}\le C\sqrt p\). This envelope holds even if the chosen hybrid depends on the replica fields and their open supports. In the full product reference all segments from the origin to a hybrid are in the larger chart. Integrate the hybrid derivative of the quartic proof along the segment from zero to \(v\), and along an independent sample to take the mean. Since \(d(x,i)+d(y,i)\ge d(x,y)\) and also bounds \(d(x,i)\), one gets simultaneously
$$
 |h_j(v)|\le Cg e^{-\lambda'd_j/2}Y_{x_j},
 \qquad
 \|\partial_{\phi_i}h_j(v)\|\le Cg e^{-\lambda'd_j/2}e^{-\lambda'd(x_j,i)/2}.
                                                                    \tag{2}
$$
The value of the absolute matrix element at the origin, including its contact, cancels in the centering identity.

**Products across a cut.** Take two disjoint nonempty sets \(A,B\) of paired labels, with \(m=|A|+|B|\). The oscillation under a single swap for the product of the \(h_j\), \(j\in A\), is at most
$$
 (Cg)^{|A|}e^{-\lambda'\sum_{j\in A}d_j/2}|\phi_i-\psi_i|
 \sum_{j\in A}e^{-\lambda' d(x_j,i)/2}
                      \prod_{l\in A\setminus\{j\}}Y_{x_l}.
$$
Use the corresponding second product at site \(i'\) in the replica covariance inequality. Cauchy–Schwarz contributes the square root of the connection probability, bounded by \(\sqrt2 e^{-\kappa d(i,i')/2}\). The other factor is an \(L^2\) norm of a product of exactly \(m\) nonnegative random variables: the two single-site differences and the \(m-2\) remaining envelopes. Hölder with all single-variable norms in \(L^{2m}\) bounds it by \((C\sqrt m)^m\), without an independence assumption. Reserve half of each of the three spatial exponentials along \(x_j,i,i',x_k\) for summation. For the same fixed \(\ell>0\) as in the fixed-degree proof this gives
$$
 \left|\operatorname{Cov}\left(\prod_{j\in A}h_j,\prod_{k\in B}h_k\right)\right|
 \le |A||B|(Cg\sqrt m)^m
 e^{-\ell[\sum_{j\in A\cup B}d_j+d(A,B)]},                       \tag{3}
$$
where \(d(A,B)\) is the minimum distance between their anchors. Likewise an individual moment of \(m\) centered entries has absolute value bounded by \((Cg\sqrt m)^m e^{-\ell\sum_j d_j}\) by (2).

**All pairings.** Joint cumulants in degree \(n\ge2\) are unchanged by centering each argument. Indeed the logarithm of a moment generating series changes only by its degree-one term. Take a longest edge of a minimum spanning tree on the \(n\) anchors, and denote the two vertex sets separated by its deletion by \(A,B\). Their distance is that edge length and is at least the spanning-tree length divided by \(n-1\). In the cumulant partition formula replace, block by block, the expectation in a block by the product of its \(A\)- and \(B\)-side expectations. Their final cumulant is zero, as the two sides are now independent. A telescoped term has one mixed-block covariance (3); its other centered moments retain their full powers of \(g\), with total degree \(n\). Consequently
$$
 |\operatorname{cum}(f_1,\ldots,f_n)|
 \le n^3 (Cg\sqrt n)^n\!
 \sum_{\pi\;\mathrm{partitions}} (|\pi|-1)!\,
 e^{-\ell\sum_j d_j-\ell\operatorname{MST}(x_1,\ldots,x_n)/(n-1)}.
$$
Each ordered partition can be obtained by cutting a permutation into nonempty consecutive segments, so the displayed combinatorial sum is at most \(2^{n-1}n!\). The internal pair edges and a minimal anchor spanning tree together connect every endpoint. Take \(\theta_n=\ell/[2(n-1)]\). The remaining half of the decay sums each site relative to the fixed root as in [the original fixed-degree argument](fixed_degree_connected_native.md). At degree \(2n\) the negative Grassmann logarithm is \((-1)^{n+1}\) times the signed sum of these cumulants over all \((2n-1)!!\) pairings. This proves (1); at sixth and eighth degree the powers are respectively \(g^3\) and \(g^4\).

**Common-exponent test.** The grid-sign example in the [fixed-degree proof](fixed_degree_connected_native.md) is unchanged if the observable at each grid vertex is multiplied by \(g\), or represented by the single retained entry of a disjoint two-coordinate skew block \(f_x=gX_x\). Each connected marked coefficient at full support then has magnitude \(g^{k^4}e^{-a k^2}\). Any fixed positive source-radius factor and the fixed coupling produce only an exponential cost in \(k^4\); the proposed common tree weight grows exponentially in \(k^5\). Thus the improvement in (1) leaves the precise obstruction to obtaining a common tree exponent from diameter-only inputs intact. This is a counterexample to the general inference, independent of the native action. A common source radius, all physical test-row coefficients and subsequent-scale stability under the native integration remain additional C11 requirements.

The [exact exterior-algebra replay](verify_native_centered_degree.py) compares the connected logarithm of a mixture of non-diagonal skew kernels with the signed sum of centered joint cumulants including every pairing up to eight generators. It also checks the correlated-sign example by direct summation. These finite identities check the centering, normalization and powers for the specified examples.
