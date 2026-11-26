# Separated sources in the sampled negative-mass joint Wilson operator

Use the original two ratio-three blocks on the cubic thermal torus of fine side $N$, the fixed admissible October patches, and the original joint fine and intermediate Majorana matrix $\mathcal L$. Integrate the final gauge links. Fix $K,b>0$ and $k\ge0$. The Wilson inverse coupling, first outgoing stiffness and bare test mass obey
$$
\beta=4\log N/K,\qquad z_1=b\beta,\qquad -k/\beta\le m\le0.
$$
Let $S,T$ be deterministic sets of fine or intermediate spinor slots separated by $l$ in the final nine-cell graph. Let $P_S,P_T$ be their orthogonal projections. Under the absolute joint Pfaffian law the original sampled propagator satisfies, for all sufficiently large compatible $N$,
$$
\mathbb E_{\rm abs}\|P_T\mathcal L^{-1}P_S\|
\le C\bigl(e^{-cl}+e^{-c\beta^3}\bigr).
$$
The same bound holds for the integral of the supremum of absolute unnormalized two-row coefficients over unit rows on $S,T$, divided by the **signed** partition function. The charge is unitary on each site. Constants may depend on the fixed patches and $K,b,k$. The negative orientation has probability at most $C e^{-c\beta^3}$. In this calculation the matrix is inverted at its sampled links. [Joint charge, source tensors and measure](logarithmic_joint_sources.md)

Let $F_0$ be the absolute normalized Pfaffian, $F_1$ the comass of the two-row complementary Pfaffian, and $\nu$ the positive Wilson and October gauge measure before fermion insertion. On invertible fields $F_1=F_0\|\mathcal L^{-1}\|$. On singular fields the two-row numerator still exists as a polynomial and its modulus is at most $F_1$. The [original source comparison](logarithmic_joint_sources.md) gives $\int F_1\,d\nu\le C\int F_0\,d\nu$ uniformly on this mass window. A bad rectangle has at least half its nine-cells failing the original joint fine-plaquette or outgoing-link test. For rectangles with sides between $R$ and $2R$, the [local Haar comparison](logarithmic_joint_tail.md) bounds the chance of failure by $e^{-c_0\beta R^4}$ under either normalized $F_0$ or $F_1$. The constants and lower thresholds for $R,\beta$ are uniform in $R$ while the enlarged rectangles fit on the torus. On a good rectangle the massless joint form has floor $a_0/R^2$, with $a_0=365991/1152823688$ from the same estimate. These statements use the actual shared frame tags and the correct conditional law of the bond tags.

**Two box sizes.** Choose a fixed integer $R_0$ with $c_0R_0^4>2K$, above the geometric threshold. The probability of any bad rectangle at this size under either law is at most $N^4 e^{-c_0\beta R_0^4}\le e^{-c_0\beta R_0^4/2}$. On the complementary event the full massless form has a volume-independent floor; the mass term $m\|x\|^2$ only acts on the fine spinor $x$. For large $\beta$ the massive floor stays above $a_0/(2R_0^2)$. Conjugation by the exponential of a fixed small positive slope times the distance from $S$ then gives $\|P_T\mathcal L^{-1}P_S\|\le C e^{-cl}$, since the eight fine Wilson hops are the only terms that can cross a nine-cell face. On the exceptional event the integrated two-row numerator is at most $Ce^{-c\beta}\int F_1\,d\nu$. This proves the asserted distance bound for $l\le\beta$.

Now take
$$
R_\beta=\left\lfloor\sqrt{\frac{a_0\beta}{8(k+1)}}\right\rfloor .
$$
For large $N$ this exceeds the fixed geometric threshold and its collars fit in every direction. The probability of any bad rectangle of this size under either law is at most $N^4e^{-c_0\beta R_\beta^4}\le C e^{-c\beta^3}$. Otherwise the full joint massless form has floor at least $8(k+1)/\beta$. Write $P$ for projection onto all slots in good rectangles at the **fixed** size $R_0$. This second partition need not align with the large rectangles. The massless form also dominates $(a_0/R_0^2)P$ on every configuration, since the other internal box forms and omitted interbox fine kinetic energies are nonnegative. Averaging these two global inequalities and including the mass yields
$$
\operatorname{Re}\mathcal L(m)\ge\frac{a_0}{2R_0^2}P+\beta^{-1}I.
$$
On this event the joint sign is positive. The form is accretive from $m$ through positive mass by monotonicity of the fine mass term. The charge-normalized heavy-mass orientation is positive along this ray. [Orientation convention and homotopy](logarithmic_joint_sign.md)

**Distance on the sampled field.** Give a face between fixed-size rectangles length one when both pass, and zero otherwise. Within rectangles give distance zero. If $d$ is the resulting distance between the source and target rectangles, exponential conjugation at fixed slope $\alpha>0$ changes $\mathcal L$ only on the range of $P$, in norm by at most $8(e^\alpha-1)<a_0/(2R_0^2)$. On the large-box success event this gives $\|P_T\mathcal L^{-1}P_S\|\le\beta e^{-\alpha d}$ and $\|\mathcal L^{-1}\|\le\beta$.

For $l\ge32R_0$ the [cheap-path count](massless_joint_exponential_decay.md) under the $F_0$ law gives
$$
\Pr_{\rm abs}\bigl(d<l/(64R_0)\bigr)\le C N^4 e^{-c\beta l}.
$$
It applies at the massive $F_0$ as the exterior cap estimate is uniform in the mass. A path this short contains a fixed fraction of failed boxes. Disjoint enlarged collars among them can be tested successively conditional on the exterior. The count includes the possible starting boxes for the entire pair of support sets. When $l\ge\beta$ and $\beta$ is large, the volume factor $N^4=e^{K\beta}$ is absorbed into the exponential. On large-box success the integral divided by $\int F_0\,d\nu$ is then bounded by $C\beta(e^{-cl}+e^{-c\beta l})\le C'e^{-c'l}$. On large-box failure the integral of the supremum of the raw two-row coefficients is at most $C e^{-c\beta^3}\int F_1\,d\nu$. The same bound controls the absolute-body projected inverse integral there. Finally the signed partition is at least $(1-C e^{-c\beta^3})\int F_0\,d\nu$ by the orientation bound. All constants are independent of the source supports. This treats the sampled two-block joint operator at its test mass; interacting mass tuning by the physical Ward determinant remains open.

**More external rows.** Fix an orthonormal frame of $2j$ source rows, with an odd number in each of $S,T$. Every Wick pairing contains a contraction joining the two sets. Thus on an invertible field the absolute coefficient divided by $F_0$ is bounded by
$$
(2j-1)!!\,\|\mathcal L^{-1}\|^{j-1}\|P_T\mathcal L^{-1}P_S\|.
$$
The first factor counts all pairings. The unrestricted inverse norm has a fixed bound on small-box success and is at most $\beta$ on large-box success. For $l\ge\beta$, any fixed power $\beta^j$ is absorbed by reducing the exponential rate in $l$. On either exceptional event use its probability under the raw $2j$-row comass $F_j$, with $\int F_j\,d\nu\le C^j\int F_0\,d\nu$ from the source comparison. The signed-normalized integral of the absolute coefficient, even after taking the supremum over the indicated frames, is bounded by $C_j(e^{-c_jl}+e^{-c_j\beta^3})$.

**Probability of a negative Hermitian eigenvalue.** At $m=-k/\beta$ with fixed $k>0$, let $L_2$ denote the sampled second Schur operator. Under the normalized absolute body or any nonzero $F_j$, and for all sufficiently large $N$,
$$
e^{-C\beta^3}\le
\Pr\!\left(\lambda_{\min}(\operatorname{Re}L_2)<0\right)
\le e^{-c\beta^3}.
$$
The large-box success estimate and first Schur substitution give the upper bound. For the lower bound insert the [finite-volume mismatch trial with corrected first Schur row](negative_mass_hermitian_lifshitz_edge.md#lower-count) on one prescribed halo of side $R=\lceil A\sqrt\beta\rceil$ away from the thermal seam. With link tolerance $1/R$ its exact Rayleigh quotient is at most $3m/(1+m)+2C/R^2$. Choose $A^2>2C/k$. The quotient is then less than $-2k/\beta$. The [finite single-halo probability estimate](massless_hermitian_lifshitz_exponent.md) is at least $\exp[-C'R^4(1+\beta+z_1+\log R)]$, since the final kernel integrates to one. The per-link interpolation bounds hold at the actual mass under every nonzero raw comass. Substituting $z_1=b\beta$ and the chosen $R$ proves the lower bound. The orientation probability has the upper bound above; the trial establishes no lower bound on sign changes. [Independent AI scope review](sampled_running_source_review.md)
