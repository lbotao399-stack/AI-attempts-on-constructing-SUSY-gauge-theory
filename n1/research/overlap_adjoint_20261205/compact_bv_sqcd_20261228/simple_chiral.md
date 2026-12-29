# Local chiral saturation in each simple-group sector

The field with zero vacuum Pfaffian can give a strictly positive contribution to a word of separated local fields. The probes in this result are centered chiral bilinears. There is no top-degree gauge-field-dependent test in the construction of the word. The calculation works in every fixed bundle class at sufficiently fine cutoff. We also give its position law, the angle-dependent version of the local products and applications to [matter sources](sqcd_chiral.md).

## 1. Setup

Use a compact simply connected simple group $S$, $Z\subset Z(S)$, $G=S/Z$ and a fixed two-form flux $\beta_{ij}$ with coweight lifts as in [Center](center.md). This use of $\beta_{ij}$ as a center element is distinct from the positive Wilson coefficient. Take the lifted prescription with this background or the direct quotient links with the indicated flux selected. The latter uses the canonical lift mismatch on the simultaneous cap. For simply connected links without background take $Z=1$. Take the actual massless adjoint Majorana overlap with four antiperiodic signs, zero angle and the supported gauge weight with positive cap. Set
$$
              \xi=k-P_{(\ ,\ )}(\lambda),\qquad
              q=2h^\vee\xi,\qquad r=|q|/2,\qquad k\in\mathbb Z .     \tag{1}
$$
Here $q$ is always an even integer since the adjoint overlap has the paired real structure, and the class is realized by [Minimal kernel section 5](minimal_kernel.md#5-which-topologies-and-which-regulator). For $q\ne0$ take chirality $\sigma=\operatorname{sgn}q$. For $q=0$ the word below is the empty insertion.

Let $f_1,\ldots,f_r$ be any fixed continuous, nonnegative scalar tests on the physical unit torus, each positive in some open set. Their supports can in particular be **pairwise disjoint**. Set $a=1/N$, $u(x)=\sum_j t_j f_j(a x)$ on the fine lattice. In the selected chirality at each site write $P_{x,c}$ for the projection on its spin doublet in a real orthonormal color frame in direction $c$. Use the coefficient $[t_1\cdots t_r]$ of the insertion
$$
  \prod_{x,c}\left[1+u(x)
      \left(\tfrac12\lambda^T C P_{x,c}\lambda-1\right)\right].       \tag{2}
$$
Here $\lambda$ in the fermion expression is the gluino. All coincident terms are specified by this polynomial. It is independent of the real color frame. Indeed the quadratic belonging to each line is decomposable and squares to zero, so one can sum the quadratic forms in the exponential after factoring the scalar $\prod_x (1-u(x))^{\dim G}$. This is the contact convention in [Reflected chiral powers](../reflected_chiral_powers.md) and [Separation](../chiral_bilinear_separation_law.md), at the revision of [Start](simple_start.md). The coefficient with one test on a region disjoint from the others there is the integrated ordinary centered bilinear. Multiplying each profile by $a$ gives a dimension-three lattice smearing in geometric four-volume units. We keep (2) for the present normalization.

**Result.** The undivided integral of this coefficient is strictly positive at every sufficiently fine cutoff, for every finite positive Wilson coefficient. Its density vanishes outside configurations with precisely $|q|$ complex zero modes of the selected chirality and no others. It is nonnegative pointwise. This includes $q=0$ with the requirement of no zero modes. When $P_{(\ ,\ )}(\lambda)$ is nonintegral, the vacuum is identically zero on this flux, so one must not divide there by its own vacuum. The undivided chiral assertion still holds. The pressure in the logarithmic regime is given in [the sector estimate](simple_pressure.md).

For example:

* On simply connected $SU(N_c)$ the first unit of topological number needs $N_c$ bilinears. The first numbers for $G_2,F_4,E_6,E_7,E_8$ are respectively $4,9,12,18,30$.
* On the two-color center background with one unit on each of the $12$ and $34$ planes there is a sector with $q=2$, requiring only one positive-chirality bilinear. The same holds on the corresponding $SU(N_c)$ full-center background by $P=(N_c-1)/N_c$ and $k=1$.
* On the $G$ bundles with $P$ integral, the class with $k=P$ has a strictly positive contribution already to the massless vacuum on sufficiently fine meshes, even if a chosen constant-curvature or flat test connection has accidental zero modes.

## 2. The mixed determinant on the kernel

The next calculation works also on a massless real matter block. Suppress the gauge integral and write $D$ for the half-overlap. Let $B$ be the multiplier $u$ on the chosen chirality and zero otherwise. Allow an independent strength on each of the orthogonal quaternionic lines for the derivation. With $p(B)$ the **undivided** Pfaffian integral of the polynomial (2),
$$
                     p(B)^2=\det_{\mathbb C}(D+(1-D)B).             \tag{3}
$$
For small strengths this follows by multiplying the shifted Pfaffian with shift $C B(1-B)^{-1}$ by the factored scalar of section 1 and squaring. The scalar square is $\det(1-B)$ and the charge matrix has determinant one. Polynomial continuation removes the restrictions. An opposite-chirality zero mode is killed by the matrix on the right of (3), so all coefficients then vanish.

Suppose instead the entire kernel lies on the chosen chirality, and write $E$ for an isometry from $\mathbb H^{r'}$ onto this kernel in quaternionic notation. Put $P=EE^*$ and $K=(D|_{1-P})^{-1}(1-P)-(1-P)$, extended by zero on $P$. The restriction is invertible by normality, and $K$ anticommutes with chirality by the Ginsparg–Wilson identity. Multiplying the matrix in (3) on the left by $P+(D|_{1-P})^{-1}(1-P)$ gives
$$
                         1-P+PB+KB .
$$
In the order kernel, remaining selected chirality, opposite chirality, the middle row has the identity in its own block and zero elsewhere, and the last column has only its own identity. The determinant is $\det(E^*BE)$. The removed factor contributes the determinant of the nonzero part of $D$, positive since nonreal eigenvalues pair by conjugation and the only nonzero real point of the circle is one. It follows for nonnegative strengths that
$$
     p(B)=p_{\rm red}\det_{\mathbb H}(E^* B E),\qquad
     p_{\rm red}=\prod_{\sigma_j(D)>0}\sigma_j(D)^{1/2}.            \tag{4}
$$
The product is over the full complex singular list. For a nonnegative quaternionic Hermitian matrix, $\det_{\mathbb H}$ denotes the product of its eigenvalues counted once per quaternionic dimension, equivalently $\sqrt{\det_{\mathbb C}}$.

To fix the sign, first allow strictly positive strengths below one on a full paired basis of **both** chiralities. The shifted matrix $D+B(1-B)^{-1}$ has strictly positive Hermitian part by normality and the overlap circle. Its real oriented Pfaffian with $C$ and the positive factored scalar cannot change sign there. At equal strength $t$ it is exactly the positive mass-$t$ Pfaffian of [Regulator (4)](regulator.md#2-the-one-gluino-result). Take limits to the one-chirality case, then rescale by homogeneity. Indeed the square in (3) is homogeneous of degree $2r'$ on this subspace, forcing the polynomial to be homogeneous of degree $r'$ unless identically zero. At unit strength on the selected chirality it is nonzero. In the case $r'=0$ its value is just the unperturbed Pfaffian. This also justifies (4) as a polynomial in real strengths using the polynomial continuation of the quaternionic determinant.

Formula (4) is multiaffine in the individual line strengths by (2). Its coefficient on any $r'$ lines is obtained by giving those lines strength one and the remaining ones zero, hence is nonnegative. It follows that all polarized coefficients on nonnegative site profiles are nonnegative. The term of degree $r$ vanishes unless $r'=r$, in which case the index is exactly $q$. With $H_f=E^* f E$ the remaining density is
$$
       p_{\rm red}\,[t_1\cdots t_r]\det_{\mathbb H}
                                   \left(\sum_i t_i H_{f_i}\right). \tag{5}
$$
Multilinearity, positivity and monotonicity hold also for arbitrary nonnegative quaternionic Hermitian forms in the slots of this mixed determinant. For instance decompose each form into positive rank-one matrices. The Gram determinant of exactly $r$ such columns with strengths $t_i$ is their nonnegative squared volume times $\prod_i t_i$, by taking the complex determinant of the quaternionic column matrix and then its modulus. This proves positivity of the polarization and hence monotonicity.

At the common smooth sample of [Minimal kernel section 4](minimal_kernel.md#4-sampling-a-common-minimal-connection) every $H_{f_i}\ge c_i 1$ uniformly for large $N$. Thus (5) is at least $r!\prod_i c_i$ times $p_{\rm red}$ there. It is at most $r!\prod_i\|f_i\|_\infty$ times $p_{\rm red}$ everywhere on that sector. Continuity of the full undivided coefficient gives a neighborhood of positive Haar measure in the desired flux at each sufficiently fine cutoff. This proves section 1. The argument also proves that the subgroup of the axial circle fixing **all** centered local words at trivial imposed flux is exactly $\mathbb Z/(2h^\vee)$ at these cutoffs. The inclusion is the index law, the reverse inclusion is the unit-class word in (5) with disjoint supports. This last necessity at finite cutoff does not imply a nonzero limiting amplitude.

## 3. Position law and diagnostics

For $r>0$ normalize (5) by the integral with all profiles equal to one. Equivalently, take the probability on the indicated pure kernel sector with gauge weight times $p_{\rm red}$. Given the field, select a set of $r$ quaternionic lines with the nonnegative weights of section 2 divided by $p_{\rm red}$. These sum to one. Put them in a uniformly random order and record their sites $X_1,\ldots,X_r$. This is an exchangeable probability with generating polynomial of the unordered marks given by (4). Individual color-line draws depend on the chosen frame. The law of the sites does not.

Write $\tau=\operatorname{Tr}_{\mathbb C}/2$ on the kernel. Differentiating the determinant at the identity gives
$$
 \begin{aligned}
  \mathbb E[f(X_1)\mid U]&=\tau H_f/r,\\
  \mathbb E[f(X_1)g(X_2)\mid U]
       &=\frac{\tau H_f\,\tau H_g-\tau(H_f H_g)}{r(r-1)}
                                                  \quad(r\ge2).
 \end{aligned}                                                       \tag{6}
$$
Coordinates in the profiles use the physical scale. The unconditional one-point marginal is uniform by translation invariance. In the lifted description a translation can change the representative of $b$ by a coboundary, undone by the corresponding central change of links, which leaves every adjoint line unchanged. For $f(x)=e^{ip\cdot x}$ and $g=\bar f$ the second formula has numerator $|\tau H_f|^2-\tau(H_f H_f^*)$ by bilinear extension. In particular it lies after normalization between $-1/(r-1)$ and one. At $r=2$ this recovers the two-point Fourier law of Separation. For any site set $A$ the conditional generating function of the number selected in $A$ is
$$
      \det_{\mathbb H}(1+(z-1)H_{\mathbf1_A})
         =\prod_{j=1}^r(1-\lambda_j+\lambda_j z),\qquad
                             0\le\lambda_j\le1 .
$$
It is the law of a sum of independent Bernoulli variables with these parameters. After gauge integration it is a **mixture** of such laws. For example the conditional variance is bounded by $r/4$, whereas the variance of the conditional mean must be included for the full variance. These identities give concrete checks on a sampling of the anomalous source rather than the vacuum, which assigns the selected configurations probability zero.

## 4. Angle and local counterterms

In the untwisted simply connected case let $m=2h^\vee$. For any centered physical polynomial $F$ with link coefficients let $\rho_\alpha$ multiply the two types of centered letters by $e^{\pm i\alpha}$. At the regulated level
$$
      I_\theta(F)=I_0(\rho_{\theta/m} F),\qquad
      I_\theta(1)=I_0(1) ,                                         \tag{7}
$$
where $I_\theta$ includes $e^{i\theta\nu_{\rm ad}/m}$. This follows from the **integer** count in [Start (2)](simple_start.md#2-occupied-rank-and-the-correct-cyclic-average), not just its congruence. Identity (7) includes all microscopic chiral words even when the vacuum coefficient vanishes on the contributing links. For imposed flux the same undivided identity holds, with quasi-periodicity $I_{\theta+2\pi}=e^{-2\pi iP(\lambda)}I_\theta$. For the link equations one may multiply by any class indicator before Haar integration by parts. The indicator is locally constant on the gapped support, and the supported weight and its differentiated versions vanish at its excluded boundary. Gluino deletions act at fixed links. This gives the separate class identities as in [the axial note](../overlap_schedule_axial_anomaly_dec27.md).

Here is one angle-dependent choice of **renormalized products** under the hypotheses of [Positive functional](simple_positive.md). Use only the zero-background simply connected history in this paragraph. Resolve the physical labels into integer charges by the formal circle $S_\alpha$ of Local columns and write $T_N$ for the original completed product including the scalar correction. For each list $\mathbf v$ define
$$
      T_N^\theta(\mathbf v)
          =\rho_{-\theta/m} T_N(S_{\theta/m}\mathbf v).             \tag{8}
$$
It is $2\pi$ periodic by the exact discrete intertwining of [Local columns section 3](simple_columns.md#3-preserving-more-than-the-inversion-sign). Its diagonal supports, orders, sublist rules and derivative identities are unchanged. By (7) its amplitude divided by the original vacuum is the one at angle zero on $S_{\theta/m}\mathbf v$. Thus the same two subsequences work jointly for all real $\theta$, also for any finite number of derivatives in $\theta$ on a fixed list, since only finitely many label charges occur. The physical reflection is antilinear and flips the chiralities, so it commutes with the circle action on labels. Consequently the angle-dependent forms so obtained are positive on exactly the same half spaces. This is a specific transport of the source prescription. Keeping the numerical counterterms of the zero-angle prescription fixed at every angle would require information on all integer harmonics inside a single congruence class.


## 5. Sampling a large kernel

For a supplied isometry $E$ with $2r$ columns order the ambient rows in consecutive quaternionic pairs. An arbitrary complex orthonormal basis of the invariant subspace suffices. Denote row pair $i$ by $E_i$. The probability of selecting line $i$ **first** is $\|E_i\|_{\rm HS}^2/(2r)$ by (6). The matrix $E_i E_i^*$ is a Hermitian scalar on a quaternionic line. For positive probability rotate the kernel basis into the normalized row span of $E_i$ and its orthogonal complement. In this basis the restriction of $E$ to any set of $r$ row pairs containing $i$ has a block triangular form after putting that pair first. Its absolute complex determinant factors into $\|E_i\|_{\rm HS}^2/2$ times the absolute determinant on the remaining pairs in the smaller frame. This determinant is the square root in (4) for the selected projection. Thus the conditional frame for the remaining ordered draws is the restriction of $E$ to the null space of $E_i$. Iterating gives the law with no enumeration of the subsets.

[chiral_sectors.py](chiral_sectors.py) implements this rule by orthogonal factorizations. It also computes the generating polynomial for real strengths by the paired eigenvalues of the compression and the small-order mixed moments by inclusion–exclusion. The latter has exponential cost and can suffer numerical cancellation. In numerical use a certified kernel and index should be supplied separately. The code tests the isometry and paired invariance but cannot distinguish a small singular value from an exact zero by itself.

[The tests](check_chiral_sectors.py) construct overlap-circle matrices with pure and accidental opposite-chirality zero modes, compare (4) to the single skew matrix including the summed-letter auxiliaries, and compare every ordered probability on several small examples to direct square subdeterminants. They also check (6) and the radial moment projection of [the SQCD application](sqcd_chiral.md).
