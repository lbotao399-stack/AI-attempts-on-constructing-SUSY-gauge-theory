# Absolute moments of the complete signed Ward estimator at fixed negative mass

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [ce00eb42][input]. Keep the original mass $m=-d$, $0<d_0\le d\le1/2592$, and the thermal trajectory $\beta=4\log N$, $N=3t\ge36$. The November massive-QCD [integrated source norm][norm] tests absolute size before the actual normalized source limit. The November chiral SU(5) [rate and common-limit proof][rate] assumes its admitted test family and bounds the difference of its two normalized readings. Here the positive comparison uses the magnitude of the regular Wilson–Majorana Pfaffian; we derive its source weights and keep its partition in the sign test.

Use the translation-covariant smooth mask from the [fixed-negative-mass proof](sparse_wilson_majorana_endpoint.md) with the adjoint curvature argument from the [mass-path construction](anchored_wilson_majorana_phase.md). Use only the curvature sites in this section. For $p=\operatorname{Pf}(CD_m)/\operatorname{Pf}C$ and $p_*=\operatorname{Pf}(A_*)/\operatorname{Pf}C$ keep $A_*=C\gamma_5(H+iP)$, $P=JJ^T$ and the uniform singular floor $g=c d$ of $H+iP$. Define the positive probability
$$
 d\nu_*=\frac{e^{-\beta E}|p_*|}{Z_*}\,dU,\qquad
 Z_*=\int e^{-\beta E}|p_*|\,dU .
$$
All constants below can depend on the fixed $d_0$. The bounds apply to the complete ordered rows on their original clocks, with the time antiperiodic seam transported under a translation.

## A local estimate for the regular Pfaffian

Write $q_p=\operatorname{tr}_{\bf2}U_p/2$ and $E=\sum_{p\,\mathrm{plaquettes}}(1-q_p)$. Let $L_*(U)$ be the continuous complex logarithm fixed by the two homotopies in [equation (3) of the reduction](sparse_wilson_majorana_endpoint.md). Uniformly in the field,
$$
 |L_*(U)-L_*(I)|\le C_{d_0}\left[
       \sum_{p\,\mathrm{plaquettes}}(1-q_p^2)+N^4e^{-a_{d_0}N}\right].         \tag{1}
$$
In particular center defects alone do not enter its curvature term. The finite-period remainder allows flat adjoint holonomies.

For a proof let $L_x$ be the spin-color trace at site $x$ in the two resolvent integrals defining $L_*$. It is gauge invariant and smooth in the adjoint links. Differentiate in independent unit-speed adjoint rotations on links $e,f$. Each derivative of $G$ or of the other factor in the integrand has support within a fixed distance of its differentiated link. A mixed derivative of either factor vanishes unless the links are within fixed distance, since the stencil and diagonal mask have finite support. The mask is a fixed smooth function of a sum of adjoint plaquette traces. Its first and second derivatives are uniformly bounded at fixed $d_0$. The inverses along both paths have norm at most $1/g$ and exponential off-diagonal bounds with cutoff-independent rate. From $\partial G^{-1}=-G^{-1}(\partial G)G^{-1}$, the two separated derivatives give paths visiting neighborhoods of $x,e,f$ and returning to $x$. Their total length is at least $\mathrm{dist}(x,e)+\mathrm{dist}(x,f)-C$, also when the differentiated factor lies on the trace diagonal. The single mixed derivative has both links in one fixed neighborhood. Finite-dimensional block traces and integration give
$$
 |\partial_e\partial_f L_x|\le C_{d_0}
   e^{-a_{d_0}(\mathrm{dist}(x,e)+\mathrm{dist}(x,f))}.
$$
Here distance to an edge means distance to its nearer endpoint. The same-edge second derivative is taken on its one-parameter rotation. At the flat field the first derivative in every individual link is zero. Constant color rotations conjugate that derivative in the adjoint Lie algebra and leave the scalar $L_x$ fixed. This algebra has no invariant linear functional.

For each $x$ choose a gauge frame by coordinate-ordered paths from $x$ inside its cube of coordinate radii $\lfloor N/4\rfloor$. Extend the vertex frames arbitrarily elsewhere. For a bond $e$ at distance $r\le N/8$ its framed adjoint chord from identity is at most a sum of $C(r+1)$ elementary plaquette chords within distance $C(r+1)$ of $x$. Indeed commute the final step back through the later coordinate segments; reverse steps use inverse plaquettes and preserve the chord. Both paths stay in the cube for sufficiently large $N$. This works across the periodic boundary in the centered coordinate chart. Join each framed adjoint link to identity by a shortest rotation. Write $X_e$ for its generator, so $\|X_e\|$ is bounded by a constant times its chord and globally by a constant. Taylor's integral formula along the simultaneous rotations, the zero first derivative and Cauchy–Schwarz give
$$
 |L_x(U)-L_x(I)|\le C_{d_0}\sum_{e\,\mathrm{links}}
   e^{-a_{d_0}\mathrm{dist}(x,e)}\|X_e\|^2 .
$$ For $r\le N/8$ the squared chord bound is at most $C(r+1)^2$ times the sum of the squared plaquette chords in the above ball, allowing repetitions. The number of bonds in the shell and the number of possible roots within that ball of any given face are polynomial in $r+1$, uniformly in $N$. Summing the exponential shell weights and using the exact squared adjoint chord $4(1-q_p^2)$ proves (1). Beyond $N/8$ the bounded rotation lengths give the displayed exponential remainder after decreasing its rate. All comparisons are on the original adjoint image links, so either choice of fundamental lift along the interpolation gives the same $L_x$.

Let $V=N^4$ and $S=\{x:\zeta_x>0\}$. For every $B>0$ there is a cutoff-independent $K_{B,d_0}$ such that eventually
$$
 \nu_*(|S|>K_{B,d_0} V\beta^{-2})\le e^{-BV/\beta}.                     \tag{2}
$$
Indeed $1-q_p^2\le2(1-q_p)$. At the flat field $|p_*|=p_m(I)>0$, so (1) sandwiches $Z_*/p_m(I)$ between the pure partitions at $\beta+C_{d_0}$ and $\beta-C_{d_0}$, with factors $e^{\pm C_{d_0}Ve^{-a_{d_0}N}}$. The pure mean-energy bound at these stiffnesses gives a partition ratio at most $e^{C_{d_0}V/\beta}$. Hence every event under $\nu_*$ costs at most this factor relative to pure probability at $\beta-C_{d_0}$. Each active site forces one neighboring fundamental defect above a fixed $\rho_{d_0}>0$. At most a bounded number of sites can use the same face. The [pure temporal-plaquette moment and the choice of a common axis](sparse_wilson_majorana_endpoint.md) bound the pure probability by $4\binom{3V}{h}(2^{3/2}e^{-(\beta-C_{d_0})\rho_{d_0}/2})^h$, with $h$ a fixed positive fraction of $K_{B,d_0}V/\beta^2$, rounded down. The entropy per face is $O(\log\beta)$. Increasing $K_{B,d_0}$ proves (2) and $\||S|/V\|_{L^q(\nu_*)}\le C_{q,d_0}\beta^{-2}$ for each fixed $1\le q<\infty$. The signed partition still uses its separate [lower pressure estimate](endpoint_pfaffian_pressure.md).

## The two-source cofactor at the physical separation

On the active space put $B=iC\gamma_5$ sitewise, $K=-B^{-1}+J^TA_*^{-1}J$; empty active blocks carry Pfaffian one. The [reduced unitary](anchored_wilson_majorana_phase.md) at zero energy gives
$$
 K=-\frac{I+U(m,0)}{2}B^{-1},\qquad \|K\|\le1 .
$$
Here $B^{-1}$ is unitary; multiplication on the right follows from $J^T(C\gamma_5)=(C\gamma_5)_{\rm active}J^T$. Consequently $|p|\le |p_*|$ and $Z_m\le Z_*$. Let $r_1,r_2$ be two ordered physical rows and let $p_{12}$ be their native undivided coefficient, with the same charge normalization as $p$. Write $u_i=J^TA_*^{-1}r_i^T$. The degree-two border gives exactly
$$
 p_{12}=p\,r_1 A_*^{-1}r_2^T+
    \frac{p_*}{\operatorname{Pf}(-B^{-1})}
    u_1^T\,[\operatorname{Pf}(K)K^{-1}]\,u_2 .                         \tag{3}
$$
For invertible $K$ this is the skew block shear. The bracket is the matrix of polynomial Pfaffian cofactors at singular $K$. Its norm is at most one: in a unitary skew normal form its singular values are the products of all but one of the paired singular values of $K$. The formula extends across all physical zero modes. For empty $K$ the second summand is zero. In particular no vacuum division enters the raw weight $p_{12}/|p_*|$.

Use the [original spatially summed sink and origin probe][ward]. Spatial translation averaging replaces that probe by its average over its slice, with the same signed gauge expectation. Distributing the resulting factor $N^{-3}$ equally on the two rows leaves every product unchanged. For a given spin component each row on time slice $h$ now has site norms bounded by $C N^{-3/2}$ and total norm at most $C$. The clover links can extend into adjacent slices; the gluino sits on the specified slice. The gamma projections and their complete ordered electric and magnetic leaves give only a fixed number of such terms. Let $w$ denote any of the six native raw rows $\hat c_i,\hat\tau_i,\hat s_i$ before gauge integration, divided by $|p_*|$, after independent spatial and temporal origin averaging on its one history. The two actual clock choices of a centered derivative are retained. Then for every field
$$
 |w|\le C_{d_0}\left(e^{-a_{d_0}(t-1)}+\frac{|S|}{V}\right).            \tag{4}
$$
For rows at times separated by $t,t+1$ or $t-1$, the first term in (3) uses the collective off-diagonal inverse estimate between the two full slices. For the second term, summing the pointwise exponential inverse kernels over a three-dimensional slice gives, with cyclic time distance $\mathrm{dist}_T$,
$$
 \|J^TA_*^{-1}r_h^T\|^2
 \le C_{d_0}N^{-3}
    \sum_{x\in S} e^{-a_{d_0}\mathrm{dist}_T(x_0,h)} .
$$
The spatial exponential is summable uniformly in the period. The average over $h$ of this squared bound is at most $C_{d_0}|S|/V$. Cauchy–Schwarz in the common time translation bounds the mean of the product of the two leakage norms by the same quantity for any of the three lags. Restoring the antiperiodic translation signs changes none of these absolute bounds and preserves the signed physical means. This proves (4).

In particular for each fixed $1\le q<\infty$ the $L^q(\nu_*)$ norm of every one-history row is at most $C_{d_0,q}\beta^{-2}$. On two independent $\nu_*$ histories the original ordered determinant kernel, and its mean with reversed history order, have $L^q$ norm at most $C_{d_0,q}\beta^{-4}$ for either numerator or denominator. Their variances are at most $C_{d_0}\beta^{-8}$. Denote the one-history mean of a projected raw row by an overbar. Exactly,
$$
 \frac{P}{Z_*^2}=\bar s_2\bar\tau_1-\bar s_1\bar\tau_2,\qquad
 \frac{\hat\delta}{Z_*^2}=\bar c_1\bar\tau_2-\bar c_2\bar\tau_1.         \tag{5}
$$
The two complete signed means on each right-hand product are integrated independently. Thus a negative upper enclosure of the first right side at $m=-1/2592$ certifies the desired sign at that period with no partition-ratio estimate. For example a sample mean over $n$ independent pairs has variance at most $C_{d_0}\beta^{-8}/n$. This is an absolute variance estimate in the indicated positive normalization. The [previous physical numerator bound](physical_current_root_contact.md) provides a stronger bound on the absolute signed mean in its own normalization. Neither determines its sign.

## Conditioning on the actual fundamental center lifts

Fix the adjoint links in one history and any reference fundamental lifts. If $\epsilon_e=\pm1$ multiplies the lift on each link, write $z_p=\prod_{e\in\partial p}\epsilon_e$. Haar disintegration and the center-invariance of $|p_*|$ give conditional probability proportional to $\exp(\beta\sum_p q_p z_p)$. For two individual clover leaves on plaquettes $p,p'$ the cofactor on their reference rows is multiplied exactly by $z_p z_{p'}$. Thus integrating these signs multiplies that leaf-pair coefficient by its conditional expectation of $z_p z_{p'}$. This includes coincident plaquettes and arbitrary choices of reference lifts. A finite family of links with no common incident plaquette has independent signs conditional on every other link sign. If $b_e=\beta\sum_{p\ni e}q_p\prod_{f\in\partial p\setminus\{e\}}\epsilon_f$, each odd occurrence of the private sign reduces to $\tanh b_e$, and each even power to one. This can be applied before both independent integrations in (5). Conditional expectation preserves (4) since its bound uses only adjoint links. It reduces every absolute $L^q$ norm in the positive comparison. The [vacuum-divided estimator](conditional_ward_envelope.md) has a divergent second moment near an actual physical zero; (3) keeps its saturated cofactor throughout.

The [exact replay](check_regular_reference_ward_moments.py) checks 84 ordered source cofactors including saturation, 64 center-conditioned clover-leaf pairs at the original $36^4$ period and stiffness, and 243 lag and origin terms. Distinct OpenAI Codex AI review by `scope_review` checked (1), the stiffness comparison and the two different normalizations. Independent OpenAI Codex AI review by `transfer_review` checked the cofactor, spatial and temporal factors, the center conditioning, and the comparison with the previous signed-mean bound.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ce00eb422ca955da050d47f3b9d8e9f60ae0bb8a
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[rate]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L122
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/original_condition.md#L52-L87
