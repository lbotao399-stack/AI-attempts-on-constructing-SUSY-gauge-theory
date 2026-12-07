# B02: exact positive phase of the genuine primitive four-form saturation

This fixes the phase left open in the [coherent eight-null saturation calculation](b02_native_primitive_saturation_1542.md). The mark is the original pure-Weyl degree-four onsite color singlet with the deterministic **GW contact** subtraction; its reflected partner uses the original Grassmann order reversal and AP spin seam. The exact raw coefficient has positive sign, not just nonzero absolute value. This gives entrywise signs, but does not settle the arbitrary signed-smearing RP gate.

## Identify the literal mark and its reflected projector

For the original charge matrix \(C\), let \(P_x=P_{\{(x,1)\}}\Pi_+\) project onto all six color–spin rows of the positive Weyl chirality at one site. Its complex rank is six and it has the native quaternionic symmetry. Define the generating polynomial exactly as in main's [reflected chiral source powers](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/reflected_chiral_powers.md):
\[
 \sum_{j=0}^3 u^j F_j(P_x)
 =(1-u)^3\exp\left[\frac{u}{1-u}\,\frac12\lambda^T C P_x\lambda\right].
\]
Its \(F_2\) is precisely the primitive contact-normal-ordered Weyl four-form, up to the conventional positive exterior normalization. Its top symbol is \((\tfrac12\lambda^T C P_x\lambda)^2/2!\); this is the nonzero Hodge-dual color singlet described earlier. It fills any two color quaternionic spin pairs, including the two charged colors, with the original normal-ordering coefficients from the same generator.

By the actual charge/reflection relation in main's [fixed-resolution chiral reflection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/fixed_resolution_chiral_reflection.md), the projector of the reflected quadratic mass source is \(\gamma_4 r_\theta P_y r_\theta\gamma_4=P_{\{(y,0)\}}\Pi_-\), with **no minus** on the centered pair. The anti-linear order reversal does not create a separate sign on its powers as the pair is Grassmann even. The AP site seam is the actual signed permutation \(r_\theta\); its unit factors cancel within the reflected onsite projector. The common color holonomy is never identified with the spin holonomy. Thus
\(\Theta F_2(P_y)=F_2(P_{y,-}^{\rm ref})\) with the real coefficients displayed above.

## Exact raw pointwise nonnegativity, including this mixed Gram entry

For a positive physical mass \(m\), write \(T_m=D_m^{-1}\). Decompose \(P_x\) and \(P_{y,-}^{\rm ref}\) into mutually orthogonal quaternionic lines \(P_i\) (complex rank two each), and let \(S_i=\lambda^T CP_i\lambda/2\). Couplings \(u_i\) on all distinct lines give the centered generating expectation
\[
 G_m(u)=\mathbb E_{m,U}\prod_i[1+u_i(S_i-1)],\qquad
 G_m(u)^2=\det[I+(T_m-I)B],\quad B=\sum_i u_iP_i.
\]
This follows by \(S_i^2=0\), the positive vacuum Pfaffian, and the determinant/Pfaffian identity; it is independent of the pointwise line frame. The real unsquared \(G_m\) has \(G_m(0)=1\) by physical orientation. For \(u_i\ge0\) the determinant equals \(\det[I+B^{1/2}(T_m-I)B^{1/2}]\), nonzero since the Hermitian part is at least one from the exact overlap circle. Hence \(G_m\) stays positive on this real orthant. Because it is multiaffine, every coefficient is nonnegative: turn off unused variables and take a joint large positive limit of the selected variables, so that their product coefficient is the highest power. Summing the pair-product coefficients that constitute \(F_2\) at the two sites gives
\[
 \mathcal M_U(y,x):=\int_{\rm Berezin}(\Theta F_2(P_y))F_2(P_x)\,\exp(\ldots)\,d\lambda\ \ge0
\]
at \(m>0\). Multiply by the native positive vacuum **before** taking \(m\downarrow0\). The resulting finite raw Berezin coefficient is continuous to mass zero, so the nonnegative sign holds pointwise at every field, also on a Pfaffian-null stratum. This dependence on the original mass regulator is a polynomial sign argument only; no positive-mass denominator or changed physical measure survives. No reflection invariance of an individual field or conditioned chart is needed for the entrywise sign.

## Exact unit phase and magnitude at the coherent kernel

On the true alternating charged-periodic coherent configuration, the kernel splits as \(S=S_+\oplus S_-\), \(\dim_\mathbb C S_\pm=4\). In each chirality these are the two charged colors times the two Weyl spin rows. Each normalized mode has site profile \(V^{-1/2}\) with the actual charge-dependent spatial momentum; both literal adjacent slices are sampled in their actual frames. Compression of the full onsite Weyl projectors to \(S\) is consequently **exact**:
\[
 P_S P_x P_S=V^{-1}\Pi_{S,+},\qquad
 P_S P_{y,-}^{\rm ref}P_S=V^{-1}\Pi_{S,-}.
\]
The neutral rows vanish on the kernel. Spatial phases cancel with their conjugates in each compressed projector, including when \(x\ne y\); this evaluation is not an overlap of phases at different sites. Each chirality holds two quaternionic slots, so the leading homogeneous degree-four part in \(s,z\) of the actual raw source Pfaffian for \(C(D+sP_x+zP_{y,-}^{\rm ref})\) is
\[
 +\,p_{\rm red}\ V^{-4}s^2z^2.
\]
Indeed all **eight** soft rows must be saturated; no hard row or lower mixed-degree term can appear in this leading order. Its absolute coefficient follows from the two rank-four chiral soft blocks, and its orientation is the same as the physical reference \(p_{\rm red}=\lim_{m\downarrow0}m^{-4}p_m>0\), by setting \(s=z>0\) on the soft block. The polynomial generator factors \((1-u)^3(1-v)^3\) and substitutions \(s=u/(1-u)\), \(z=v/(1-v)\) leave this leading \(u^2v^2\) coefficient intact. This independently checks the positive sign, including the anti-linear reversal, in the standard \(F_2\) normalization:
\[
 \boxed{\mathcal M_*(y,x)=+p_{\rm red}V^{-4}}.
\]
A chosen unit exterior normalization multiplies this by a strictly positive constant. Wilson \(H\) remains gapped and all fundamental plaquettes lie strictly inside the original smooth positive collar for the same small fixed coherent angle, as in the explicit zero proof. The temporal spinor is still AP in the neutral channel and on the original spin line. Effective periodicity only in the charged kernel is due to multiplication by its genuine common temporal adjoint holonomy.

The prior fixed-\(S\) Grassmann completion and low leg bound now yield \(\mathcal M_U(y,x)=p_{\rm red}V^{-4}(1+o(1))\) uniformly throughout the full-dimensional transverse Haar chart in this normalization. Hence the conditional massless mixed Gram has **positive** entries of scale \((Va)^{-4}\) and leading positive rank-one all-ones contribution on any packed spatial subset. The coherent reflection-interchanged layer pattern swaps occupied and unoccupied layers and inverts the common holonomy; the sign proof and exact kernel saturation are unchanged. A reflection-invariant conditional union can therefore be taken without risking a phase cancellation. The earlier raw numerator and genuine Pf-weighted arc denominator still enforce the \(N^{24}\) entry scale, not the scale of an inverse first-moment estimate.

## What this does and does not certify

The fixed small product chart and its reflected companion remain index zero (the coherent kernel is equally split, the native Wilson gap stays open, and index is constant). The original axial selection therefore makes the degree-four contact-subtracted one-point function zero there, because it would require \(|\nu|=4\). Thus the constant and any nonzero nonnegative real smearing of these degree-four site marks give an exactly positive two-dimensional conditional reflected form on the reflection-symmetric conditional law. The same index-zero selection already controls distinct degree powers at one site as in the cited main result.

For a general complex spatial linear combination of these same-degree onsite marks the leading large matrix is rank one. Every combination with zero coefficient sum annihilates this positive leading matrix. The sign of the residual on that subspace is not implied by entrywise positivity or by first inverse moments; a matrix \(\mathbf1\mathbf1^T-\epsilon I\), for instance, has positive entries at fixed small \(\epsilon\) but is negative on the orthogonal complement. This is a logical limitation, not a claim that the physical residual equals that example or admits a negative square. No control of the chart's unrestricted Gibbs probability, ambient sign, score change or full B02 gate follows.
