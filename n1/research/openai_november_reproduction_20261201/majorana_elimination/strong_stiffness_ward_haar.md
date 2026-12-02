# The original signed Ward determinant at small Wilson stiffness

Wilson–Majorana B08, [Issue 107][issue]. Human operator Li Botao, OpenAI Codex. Keep the November [marked integration][qcd] and [same-vacuum pairing][su5] prescriptions on the original compact links, with periodic gauge fields, the antiperiodic temporal gluino and the unsmeared bare clover. Fix $N=3t\ge36$ and the bare mass in the physical cap. Let $\beta=4/g^2$. Use the undivided Berezin cofactors and remove the common positive Wilson factor $e^{-6N^4\beta}$ from each gauge integral. At each separated reading the first possible row coefficient occurs at $\beta^2$; the first possible coefficient of either two-history determinant occurs at $\beta^4$. Both coefficients are finite sums with uniform weight on the 24 rotations of a cube on every link. At $N=36$ the stripped rows and both determinants are even entire functions of $\beta$.

## Center integration with the physical sources

Condition on all adjoint links. Choose any fundamental lifts, and average independent signs $z_e=\pm1$ on the links. For an unoriented plaquette $p$ let $z_p$ be the product of the four signs and $q_p=\operatorname{tr}_{\mathbf2}U_p/2$ its fundamental half-trace in those lifts. For two individual oriented clover leaves $A,B$ at the separated sites, the stripped Wilson factor in the marked row acquires the conditional scalar
$$
 \mathbb E_z\left[z_A z_B
       \exp\left(\beta\sum_{p\;\mathrm{plaquettes}}q_p z_p\right)\right].
 \tag{1}
$$
The gluino cofactor depends only on the adjoint links and may retain either sign. Each original leaf carries one lift sign, including for the reversed orientation. The two leaves have disjoint edge sets also at $t\pm1$.

A product of face signs has mean one exactly when the faces of odd multiplicity have empty mod-two edge boundary, and zero otherwise. A nonempty closed face set has at least six plaquettes. To see this, choose an axis along one face edge. Its mid-slab slice gives a nonempty closed spatial edge chain of length at least four. If at least two slabs are traversed there are at least eight faces. With just one slab, each of its two distinct ends must also contain a cap face to cancel the boundary there. The proof applies on the periodic lattice in all four directions.

Thus orders zero, one and three of (1) vanish; at order two the inserted faces must be $A,B$ in either order, and the coefficient is $q_Aq_B$. At order four six face occurrences are counted including the marks. A nonempty closed support of size six must be the boundary of an elementary cube: the single four-edge slice is an elementary square and its two single-face caps are its translates. The separated $A,B$ cannot both belong to such a cube. Only even multiplicities therefore contribute. Their coefficients give
$$
 \beta^2 q_Aq_B+
 \beta^4q_Aq_B\left[\frac12\sum_{p\;\mathrm{plaquettes}}q_p^2-
                              \frac{q_A^2+q_B^2}{3}\right].
 \tag{2}
$$
At even $N$ all odd coefficients vanish: multiply every link on the periodic lattice by $(-1)^{\sum_{\nu<\mu,\;\mathrm{axes}}x_\nu}$ for the link from site $x$ in direction $\mu$. This changes every $q_p z_p$ to its negative and preserves $z_A z_B$. For odd $N$, the order-five coefficient also vanishes. An odd-area closed subset of at most seven faces fits, component by component, in a lifted coordinate box since $N\ge36$. There it bounds a mod-two cubical three-chain, whose elementary cube boundaries all have even area. This contradicts odd area. Taylor expansion of (1) through (2) therefore has remainder $O_N(\beta^6)$ at every admitted fixed period, uniformly in the lifts, since $|q_p|\le1$.

In the $\beta^2$ coefficient each clover leaf of the original source is dressed by its own half-trace before its usual four-leaf sum. The resulting marks descend to the adjoint field. For a plaquette $U_p$, Cayley–Hamilton gives $q_p(U_p-U_p^\dagger)=(U_p^2-(U_p^\dagger)^2)/2$. In quaternion components its imaginary vector is the scalar part times the imaginary vector of $U_p$, a fixed linear function of $\operatorname{Ad}U_p-(\operatorname{Ad}U_p)^T$ in the original color frame. All Clifford matrices, centering and spin projections act afterward. Integrate this row with the original oriented two-gluino cofactor against independent Haar links. The $\beta^4$ coefficient of each determinant is the original ordered sum of products of two such independently integrated rows. Its $\beta^6$ coefficient uses one order-two row and one order-four row in both orders. These are statements about bare marked polynomials, so no inverse background matrix or division by a Haar partition is needed.

## Exact finite rotation sums

In the hopping exponential every link variable occurs through minors of $R\oplus R$, where $R$ is its adjoint rotation. Each minor is a product of two exterior powers of $R$, each of degree at most one since $\wedge^2 R$ is the oriented dual rotation and $\wedge^3 R=1$. Berezin extraction of a fixed two-gluino cofactor preserves this degree bound. [Bond proof](finite_wilson_link_cubature.md). On any individual edge at most one of the two separated dressed marks adds a rotation. Thus the first row coefficient has degree at most three per rotation. Its Haar integral equals the uniform product average over the 24 proper signed permutation matrices: in spins $j=1,2,3$ the mean character
$$
 \frac{2j+1+8\chi_j(2\pi/3)+6\chi_j(\pi/2)+9\chi_j(\pi)}{24}=0,
 \qquad \chi_j(v)=1+2\sum_{k=1,\;\mathrm{positive\ spin\ weights}}^j\cos(kv).
$$
The group average on each spin is the orthogonal projection onto its invariant space; its trace here is zero. Constants are integrated with weight one. Tensoring up to three vector factors involves only spins zero through three. Apply the one-link identity at every edge, retaining independent copies for each determinant factor.

In (2) the additional invariant satisfies $q_p^2=(1+\operatorname{tr}\operatorname{Ad}U_p)/4$, so the next row coefficient has degree at most four per rotation. The group of 60 proper rotations of the icosahedron integrates it exactly. Its multiplicities are given by angles $0,\pi,2\pi/3,2\pi/5,4\pi/5$ with counts $1,15,20,12,12$. Their mean characters vanish in all spins one through five. The [rational replay](check_strong_stiffness_ward_haar.py) verifies these projections and the low-order face coefficients. The original lower-endpoint sign still requires evaluating or bounding the resulting signed integrals. The finite reduction concerns small stiffness at fixed cutoff.

## Separation in the conditional lift covariance

There is a cutoff-independent restriction on which Taylor orders can connect the two marks even before doing the gluino integral. Give each plaquette its own scalar $J_p$ and set it to $\beta q_p$ after differentiation. Apart from the independent $\cosh J_p$ factors, the unmarked center partition function is the sum over closed mod-two face sets of the products of $\tanh J_p$ on their faces. Decompose each nonempty such set into edge-connected components. Each component is itself closed, and admissible components in a collection have no shared edge. The formal logarithm therefore has only connected collections of components, where incompatibility is sharing an edge. Indeed, after assigning one formal activity per component, any monomial on disconnected families has zero log coefficient, since on setting the other activities to zero the partition polynomial factors across the two families. This proof counts repeated components with multiplicity.

For $A\ne B$ the connected conditional covariance of $z_A,z_B$ is $\partial_{J_A}\partial_{J_B}\log Z$ at these sources. The independent $\log\cosh$ terms drop out. Let $L$ be the cyclic distance in time steps between the time supports of $A$ and $B$, with a temporal plaquette occupying its entire closed unit interval. Each contributing connected collection must meet at least $L$ mid-slabs. In every slab crossed, at least one of its closed components has a nonempty spatial one-cycle there, costing at least four temporal faces. If all $N$ slabs are crossed the cost is at least $4N$. Otherwise the projection of the connected collection is one proper interval. The first crossed slab requires a cap face on its outside slice in a component crossing that slab, and the last slab requires a distinct cap on its other outside slice. The cost is at least $4L+2$. For the separated clocks here $4N\ge 4L+2$. Two derivatives lower the degree by at most two. Hence this conditional covariance vanishes to order at least $4L$ at zero stiffness for every exterior. For two aligned spatial square marks at separation $L$, the boundary of their unit-square prism has $4L+2$ faces and gives a square-free monomial of this degree before differentiation. It has no nonempty proper closed subset, so its logarithmic coefficient is one. The bare signed Ward limit (2) includes the product of the separate conditional means.

## A cutoff-independent finite-stiffness bound

For $0\le\beta\le1/8192$ and every fixed exterior the conditional connected covariance obeys
$$
 \left|\mathbb E(z_A z_B)-\mathbb E(z_A)\mathbb E(z_B)\right|
 \le \frac{8192^2}{31}(8192\beta)^{4L}.
 \tag{3}
$$
The expectations use the center law with all couplings $J_p=\beta q_p$ in (1), normalized by its conditional partition. The bound is uniform in the signs and sizes of the $q_p$.

Here is an elementary zero-free estimate for the required source derivatives. For any allowed face subset $S$ let $Z(S)$ be the closed-face polynomial above restricted to $S$. In its component expansion a component containing a specified face $p$ prevents all components touching its closed edge-neighborhood. A face has at most 20 edge-neighbors. There are at most $400^{j-1}$ connected sets of $j$ faces containing $p$: traverse a deterministically chosen spanning tree from $p$ and back in $2j-2$ steps, each with at most 20 choices. The walk determines its visited set.

Inductively, if $|\tanh J_p|\le1/2048$ at all faces, then $Z(S)$ is nonzero and
$$
 \left|Z(S)/Z(S\setminus\{p\})-1\right|<1/32\qquad(p\in S).
$$
The empty partition is one. Partition configurations according to the component containing $p$, or leave $p$ empty. After dividing by $Z(S\setminus\{p\})$, remove the closed neighborhood of a chosen component one face at a time. Its $j$ faces remove at most $21j$ factors and the induction hypothesis bounds their product of inverse ratios by $(32/31)^{21j}<2^j$. The sum of absolute contributions is at most the geometric series with first term $1/1024$ and ratio $400/1024$, whose sum is $1/624<1/32$. This proves the induction and bounds the analytic logarithm of the single-face ratio by $1/31$.

Allow complex $|\beta|\le1/8192$ and vary each of $J_A,J_B$ independently by at most $1/8192$. Throughout the two source discs $|J_p|\le1/4096$ implies $|\tanh J_p|\le2|J_p|$ by the power series bounds for $\sinh$ and $\cosh$ on this disc. The mixed derivative of the logarithm of the single-face ratio with $p=A$ is the connected covariance: the deleted partition has no $J_A$ and the factored $\log\cosh$ terms have zero mixed derivative. Cauchy's estimate on the two discs bounds this derivative by $8192^2/31$ uniformly in $\beta$. Its zero of order at least $4L$ at $\beta=0$ and the maximum modulus principle applied after dividing by $\beta^{4L}$ give (3). At the original lag, even the smallest separation after a centered derivative and both temporal clover offsets is at least $N/3-3$. This controls the conditional covariance of the lifts independently of the residual signed adjoint gluino measure.

Distinct internal OpenAI Codex AI reviewer `transfer_review` checked the center projection, time-slice count, parity, two independent histories and finite group cubatures. No ledger change.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L67-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
