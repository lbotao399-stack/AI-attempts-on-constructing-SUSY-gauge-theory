# Second-step gap with arbitrary fundamental center curvature

Issue 112 and Wilson–Majorana B08. Li Botao, calculation by OpenAI Codex. Fix $-1/2592\le m\le0$, two centered ratio-three blocks, and the original normalized first October step. For outgoing stiffness $z\ge91/25$ the conditional Hermitian mean of the second lifted matrix exceeds $(33/2048)I$ if all fine plaquettes are central. For the exhibited October frame cutoff below two it exceeds $I/64$ throughout a period-independent neighborhood of these fields. The expectation integrates the outgoing links with the incoming field fixed. [Original cell and first Schur forms](rough_fixed_input.md) · [Independent review](projective_flat_review.md)

## Central plaquettes

Parallel transport the adjoint frame from one root on the integer cover. Every elementary path swap preserves the result because every adjoint plaquette equals the identity. Choose an $SU(2)$ lift at every vertex. In these frames all links belong to $\{1,-1\}$. Global conjugation fixes the links and preserves the patch frame score and its center constraint. Branch uniqueness therefore forces every value of the normalized minimizing frame to commute with all $SU(2)$, hence to be central. On fallback the axial paths and their center normalizations are products of signs. The connectors are central for every admissible site tag. The minimizing predictor is central by the same uniqueness argument, and the fallback predictor is one of the connectors.

For each prediction $P$ the actual outgoing bond is $uP$ for independent centered noise $u$. Its adjoint equals $\operatorname{Ad}(u)$ in these parallel frames for every admissible tag. Thus even after summing shared site tags the adjoint law is the same product as in the flat calculation. The first Wilson operator and first fermion row also depend only on the adjoint links and their original thermal sign. Around the cycles the flat $SO(3)$ holonomies commute and are commuting unitary matrices over $\mathbb C$. Their joint eigencharacters shift the allowed momenta in the all-momentum Bloch estimate. This works when two chosen fundamental lifts anticommute. On an odd period, constant quaternion links $\mathbf i,\mathbf j,1,1$ have plaquette $-1$ in the first coordinate plane, with commuting adjoint holonomies having no common fixed vector.

The [rational Bloch checker](sharp_flat_crossover.py) now also checks $33/2048$ at $z=91/25$ and above, on the full mass cap. Substitution into the original high-momentum, two radial Schur and coherent-row comparisons gives four strict margins greater than $1/10000$ at this target. The Bloch proof applies to the joint form before evaluating the physical first Schur lift. [Three momentum ranges](sharp_crossover_review.md)

## A volume-independent tolerance

Use the [original translated windows](rough_fixed_input.md#localization) of side $L=32768$ final cells. Put $R=3(J+3)$ for the radius of the fine frame patch, $n=(2R+1)^4$, and $D=9L+4R+40$. The patch convolution order $J$ and the kernel choices are fixed here. Suppose each fine plaquette of the enlarged box has defining chord at distance at most $\epsilon$ from either central sign. Coordinate-ordered axial gauge puts each fine link within $\delta=3D\epsilon$ of a sign by swapping at most $3D$ plaquettes. This telescoping takes place modulo the center; local $SU(2)$ lifts give the same minimum chord. Replace each link in this gauge by a nearest sign.

Every test in the minimizing branch traverses at most $16R$ links (a center-to-point, point-to-point and point-to-center route). If $16R\delta<2-\mathrm{frame\_cut}$, an admitted test has sign $+1$ on the sign-only field. Thus the center-based sign-only axial frame in any one order is an admissible trial for the minimum. In that frame every term of the actual score has price at most $(8R\delta)^2/2$ by the internal point-to-point path length. For the minimizing frame keep its routes from a specified site to the center in the score and select one of cost at most $n^2$ times that mean. Its chord is at most $8nR\delta$. Its underlying path has length at most $4R$ and is within $4R\delta$ of a sign. The selected normalized frame therefore has projective chord at most $(8n+4)R\delta$. The normalized axial alternative costs at most $16R\delta$ by its two path lengths and obeys the same bound since $n\ge2$. Each connector is within $E=[2(8n+4)R+3]\delta$ of some sign.

The original roll count is $M=3^{4J}$, an odd integer. The weights of the connectors are integer multiples of $1/M$. Their sign-weighted scalar mean has absolute value at least $1/M$. The weighted quaternion mean differs from this real quaternion by at most $E$. At $E<1/M$ it is nonzero and its unit normalization differs from the nearest sign of that real quaternion by at most $2ME$. This follows by inserting the mean divided by the norm of the real quaternion and using the reverse triangle inequality. The normalized mean minimizes the exact Wilson bond cost. The fallback predictor itself is within $E$ of a sign. This controls both predictor branches without a cutoff assumption on the predictor.

Couple the actual and flat outgoing links by the same centered noises, at each admissible tag. In the adjoint representation each outgoing link then changes by at most $4ME$ in operator norm. The four-edge cell paths, the $1/9$ row normalization and the contraction bound on both rows give Gram error at most $32ME$. The fine Wilson form and first block together cost at most $40\delta(\|x\|^2+\|y\|^2)$ on fine and intermediate spinors $x,y$. Thus it suffices to choose
$$
 \delta=3D\epsilon<
 \min\!\left\{\frac{2-\mathrm{frame\_cut}}{16R},
 \frac{2^{-26}}{40+32M[2(8n+4)R+3]}\right\}.
$$
This also gives $E<1/M$. The comparison with the flat joint form costs at most $2^{-26}(\|x\|^2+\|y\|^2)$. The exhibited source cut satisfies $\mathrm{frame\_cut}\le1/(4\sqrt2)$ in the defining $SU(2)$ representation. [Source cutoff and applicability](projective_flat_review.md)

As in the original window estimate, let $B_U$ multiply each intermediate site by the sum of its squared partition weights over enlarged windows containing a folded plaquette chord greater than $\epsilon$. The first-lift gap is $h=47/2592$. The joint good-window cost, localization, and the physical Schur spinor give
$$
 \mathbb E[\operatorname{Re}L_2\mid U]\ge
 \left(\frac{33}{2048}-A\right) I-
 \left(\frac{33}{2048}+\frac3{2591}\right)B_U,\qquad
 A=(1+3/h^2)2^{-26}+\frac{60}{h^2(32769)^2}.
$$
Both the first and second rows lie in their original cells, so they commute with the scalar partition weights. On small compatible tori use the odd covering argument of the original proof, including the thermal seam. The following two checks are exact:
$$
 1/2048-A>1/6000,\qquad
 (33/2048+3/2591)/(1/2048-A)<95 .
$$
Hence the full mean has gap greater than $1/64$ on every good field. More generally the fraction of eigenvalues at most $1/64$ is at most $95$ times the normalized trace of $B_U$, which is the bad-window fraction. The bare signed vacuum and the integrated two-history Ward numerator require their original weights.
