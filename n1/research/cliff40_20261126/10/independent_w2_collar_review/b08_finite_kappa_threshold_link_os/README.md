# Native Wilson–Majorana: link-cut OS survives the hopping threshold

Source pin: [SUSY dca73e7869c364b5a1a712f1da1ce65a6974ef6a,
source_transfer_theorem.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md): equations (1)–(4) fix the full Wilson–Majorana source operator, (8)–(10) fix order and contact terms, (19)–(25) fix the Wilson kernel, Haar projection and ordinary (antiperiodic) coherent trace. Antiperiodic spin space is not traded for periodic spin or changed at the seam. The base is the original compact SU(2), one adjoint Majorana, finite lattice, zero external field. Take β>0 and even temporal extent 2n, with the two reflections on links.

## A. Loss of the positive inverse square root at the pointwise threshold

On a connected periodic flat spatial lattice U=I, A=0 and there are six k=0 coherent modes (two spin and three color). B(k)=1−2κ∑cos(k_i). For an occupied set I of orbitals, Eq (3)'s number-diagonal matrix entry for invertible B is
```
F[I,I]=(2κ)^|I| ∏_{j∉I} b_j.
```
This expression has no denominator and extends by Eq (4), which is defined as a finite Berezin polynomial even for singular B. At κ=1/6 the zero-momentum modes null any state omitting one. For a side-2 spatial torus, 1/6<κ<1/2 makes exactly those six b's negative; for a general fixed lattice this holds on a sufficiently small right-neighborhood. At κ=1/5 on side 2³, b(k) indexed by momentum Hamming weight is −1/5, 3/5, 7/5, 11/5. Fill five zero-momentum orbitals and one nonzero-momentum orbital. One negative factor remains in the product, so the exact quadratic form is negative on this even sector.

### Physical, not merely a color-charged matrix entry
The completely filled zero-mode space is the determinant of two real adjoint color triplets and hence invariant. Removing one color orbital leaves a hole transforming in the (dual) adjoint. Add one nonzero momentum orbital in a third spin-color triplet and contract its color with the hole by the invariant δ. The resulting nonzero six-particle state is a singlet under the global SU(2) stabilizer of U=I; each color summand has the same negative local F eigenvalue. The exact replay checks its Lie generators and eigenvalue.

Promote this value near the flat orbit to a physical section: for identity background U₀ and stabilizer-fixed vector ξ, define
```
s_ε(U)=∫_G φ_ε(g⁻¹·U) Γ(g) ξ dg ,
```
where φ_ε≥0 is a continuous bump about U₀ with φ_ε(U₀)>0. The section is equivariant, and at U₀ its value divided by the scalar bump mass tends to ξ as ε→0. Indeed the compact group action forces its contributing g to approach the stabilizer of U₀; the stabilizer fixes ξ. By continuity, after multiplying by an invariant cutoff in a sufficiently small saturated neighborhood, this gives a physical section with negative quadratic form of multiplication by H₁=vF[1]. Wilson K has strictly positive eigenvalues (Eq (25)), so K¹ᐟ² has dense range in the physical subspace. The compact selfadjoint T'=K¹ᐟ²H₁K¹ᐟ² consequently has a negative physical eigenvalue. This is a real one-step obstruction at finite volume. Above the threshold a fixed generic matrix can still have an algebraic inverse (the flat example above does); the lost factor is the positive square-root/positive inverse-square-root construction, not the algebraic inverse at every background. Neither inverse is used in the extension below. It does not assert pointwise F or physical T' are indefinite at every larger κ.

## B. Link reflection: use the gauge-kernel cut, not the local square root

Use *only* Eq (4), not the inverse, as definition of F[O]. Write H_O(U)=v(U)Fκ[O](U), a bounded multiplication operator for each fixed finite polynomial insertion with bounded continuous link coefficients. K and its positive square root are the β-dependent gauge transfer kernels of Eq (19), tensored with fermion identity. They are independent of κ.

For a half whose occupied time sites are all inside the two link cuts, group all same-slice factors into a single O_j before applying Eq (4). Let
```
A_F = K^(1/2) H_{O_1} K H_{O_2} K ... K H_{O_n} K^(1/2).
```
Extend linearly from words (unoccupied slices use O_j=1). In the source's open interval, Eq (22), cyclicity, and the graded trace rule identify the original native source insertion with this representation and identify reflection via the *anti-order* Θχ=−Cγ₀χ with the Hilbert adjoint. In particular, the two half words on the reflected torus multiply as A_F† A_G in the closure with the original temporal holonomy Haar projector P. The statement before Haar projection is valid by composing the local coherent kernels with the twisted temporal holonomy; P belongs at closure, not between slice factors. Take slice link coefficients jointly gauge invariant, or Haar-average them jointly before taking limits. For ordinary strictly-supported temporal-link observables, fix temporal links inside each half before composing; seam variables are not observed.

At fixed volume and β, each Fκ[O] is a polynomial in z=√(2κ) by finite Grassmann expansion of Eq (4) and the finite coherent outer-product expansion; A and B are polynomial in κ. These are identities of bounded multiplication operators with finitely many κ-coefficients. Their trace products with fixed K or K¹ᐟ² are polynomials in z (the two outer square roots are Hilbert–Schmidt; intermediate factors bounded). The unnormalized original finite lattice source polynomial and reflected coefficient identities are likewise polynomial after coherent rescaling from Eq (4). Equality on the open interval is therefore an identity in z. It extends the unnormalized reflected trace to every real κ>0. There is no use of B⁻¹, F⁻¹ or (vF)¹ᐟ² in this continuation; those appeared only to match the known formula on the initial interval. On real z, taking the adjoint of a matrix polynomial preserves polynomial dependence. At coincident times retain all contact terms inside Eq (4).

The numerator is now
```
Tr(P A_F† A_F)=||A_F P||²_HS ≥ 0 .
```
For mixed gauge-invariant words this is a Gram kernel. The AP spin seam is enforced by the ordinary coherent trace (Eq (21) and discussion), not the fermion-parity supertrace. For normalization, T' is selfadjoint by the same polynomial identity. T'≠0 on physical states: the completely occupied Fock vector is local-gauge invariant; at U=I its H₁ diagonal is v(U)(2κ)^q>0. Restrict to an invariant neighborhood where this stays positive, and use the dense range of K¹ᐟ². Therefore Z=Tr_phys(T'^(2n))>0. Bounded Borel half coefficients can be included at fixed lattice size by finite-measure approximation in the coefficient integrals; there is no uniform bound asserted by this continuity step.

## C. Acceptance boundaries

This closes one conditional finite link-RP input for a padded blocked algebra, not B08. No positive one-time-step transfer, site-cut RP, threshold-uniform normalized single-source operator bound, uniform control in N or volume, Wilson trajectory identification, regulator-uniform extrapolation, or continuum OS theorem is claimed. The exact replay below checks finite polynomial signs and the physical singlet at the native flat point. It is not an interacting integral or a computed mass trajectory. Periodic fermion temporal boundary conditions are excluded.

Replay: `python3 -I -B verify.py`.
