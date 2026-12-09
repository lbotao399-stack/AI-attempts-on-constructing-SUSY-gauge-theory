# The actual B02 diagonal sees only neutral quartets, with a local source gain

Pinned main: ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d. Companion to [the lowest-pair cofactor majorant](b02_soft_only_cofactor_majorant_0642.md). This concerns the fixed product slice with *one* centered, positive-Weyl terminal pair and its exact negative-Weyl reflection, multiplied by the original gauge spectator dictionary. It does not address the full off-diagonal reflected source algebra. All estimates use the same unmodified massless measure and actual \(Z_0\).

## Charge selection removes spurious charged pressure from this slice

Let \(P_+,P_-\) be the original quaternion-compatible orthogonal projections onto the two terminal chiral rows (allowing a fixed finite number of color lines), with \(P_-\) the physical reflection of \(P_+\). The terminal sources, after exactly integrating the noise contacts in the prescribed normalization, are \(t(S_+-\tau P_+)\), \(t(S_--\tau P_-)\), with \(S_\pm=\lambda^T CP_\pm\lambda/2\), \(\tau=\operatorname{Tr}_{\mathbb C}/2\). Their product is the actual pair-of-pairs coefficient in the [centered source chart](../../overlap_adjoint_20261205/reflected_chiral_powers.md), at the native row scale \(t\). The centered chart transforms by the axial charge of the chirality of each marked pair, including every contact. Since the two charges cancel, the unnormalized product density is pointwise zero at every admitted nonzero-index field. Gauge spectator multiplication does not affect this source selection.

At a singular index-zero field only a kernel with complex chiral dimensions \((2,2)\) can contribute: more than four zero directions cannot be saturated, and an equal nonzero pair of dimensions is even in each chirality. Let \(E_\pm\) embed those quaternionic rank-one kernel subspaces isometrically. Using the real orientation of the existing paired-source formula, the *exact* raw coefficient there is
\[
R_F(0;U)=t^2 p_{\rm red}(U)\,h_+(U)h_-(U),\qquad
h_\pm=\tfrac12\operatorname{Tr}_{\mathbb C}(E_\pm^\dagger P_\pm E_\pm)\in[0,1].
\]
Indeed all terms with fewer than four field slots vanish, including the subtracted contacts. The remaining four slots saturate the two chiral lines separately; the restriction of each quaternionic Hermitian mark to one quaternionic line is \(h_\pm I_2\). The nonsingular complement contributes \(p_{\rm red}\). Positivity of the undivided centered-line coefficients fixes the sign, including fields where one projection is zero. This calculation is independent of whether the four kernel directions arose on an exceptional or positive-measure set.

Accordingly the auxiliary cap \(B_{2,m}\) in the preceding B02 comparison can be restricted to **index zero** throughout for this source slice. The original \(Z_0\) is unchanged, since the vacuum Pfaffian already vanishes at every other index. The gauge pressure/energy upper bound still uses a weight \(\le1\) with integral \(\ge Z_0\), and sector index is translation invariant. Thus a need to estimate pure charged quartet atoms for this diagonal is an artifact of the unrestricted majorant, not a precise missing requirement. This restriction does not extend to source words of nonzero net axial charge.

## Optional gain on the remaining neutral atom

Write \(V=N^4\), \(W_{0,4}=\int_{\text{index }0,\;\dim\ker D=4}p_{\rm red}d\mu_\beta\), and let \(P_{+,x}\) be the physical translated mark at origin \(x\) (including its gauge paths). Suppose this family has a pointwise frame bound \(\sum_x P_{+,x}(U)\le M I\). A microscopic chiral site projection has \(M=1\); a projection with row support in a translated set of \(M\) sites satisfies the stated bound from \(0\le P_{+,x}\le\mathbf 1_{\mathrm{support}(x)}\). A physically broad or transported terminal packet requires its own frame constant; no uniform constant is assumed. The AP seam is moved by its spin-frame equivalence under simultaneous translations.

Using \(h_-\le1\), translation invariance of the *neutral-atom* law and the frame bound give, at the original fixed marks,
\[
\frac1{Z_0}\int_{\mathrm{neutral\ quartet}} R_F(0;U)\,d\mu_\beta
\le \frac{t^2 M}{V}\frac{W_{0,4}}{Z_0}.
\]
One translates the whole marked configuration as a unit and averages; the physical displacement, seam convention and gauge paths are not replaced. On each translated gauge field the sum of the \(h_+\) is at most \(M\). The same bound times a uniform spectator constant controls this atom's signed mismatch by absolute value when the spectator dictionary is bounded. It requires no low-plaquette expectation in the pseudodeterminant law. For example, \(W_{0,4}/Z_0=O(N^2)\) and \(t\asymp N^{-1}\) would yield \(O(M/N^4)\) for this contribution. No conjecture about ambient zero-set measure is needed for the bound.

Therefore the two remaining checks are genuinely distinct: the **regular** index-zero low quartet pressure under the actual gauge law, and any **neutral saturated** quartet weight with its explicit localized marks. Pure charged sectors belong to other gates and are not an impediment to this one-pair diagonal transfer. Neither missing pressure estimate is established here. No score claim.
