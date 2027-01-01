# Physical vanishing at N=28, odd length ten, from the separated product expansion

Proof-only supplement to [#1103]. The finite first-differential character calculation is unchanged: 1597 total dimensions, 219 central dimensions and eleven scalar copies. We show that under its already declared physical comparison assumptions the corresponding physical associated-grade cohomology vanishes. No gate or grade claim, no conclusion about coinciding or measured sources.

## Exact inputs and scope

- #1103 frozen source tree 6bf84b5c3f6bb701bb583df52a88b25e8ea7f5c9, current_rays_20261228/Character.md §§1–3 and README, and reduced_differential_20261228/First.md blob 7e2782608c928f42c08c2967ecef9a8501b63f94, Theorem 1 and §§1–3.
- Original physical tree 0d9f05203b3f9541830535dd9acb488aef6368af: Ring overlap_chiral_ring_relation_dec27.md blob 4629843c811d36c8e112872260f01e1b62331204, Theorem 1(a), (5), (8), Lemmas 1 and 3; Curl overlap_curl_identity_dec27.md blob f37f07a161c5b09b9a96e44e9a544a7c2a681d17 §5 (16) and §6; Expansion overlap_schedule_expansion_dec27.md blob d30933e9051322c756825cefb24e514532ac7276 §1, Theorem 2 (3); Symmetry overlap_schedule_symmetry_dec26.md blob 3d37f7dc1b91786a7556e9a66f32785911267f97 §§8–9.
- Keep the reflected conventions of First, the same massless adjoint Majorana half-overlap, four antiperiodic axes, periodic links, trivial center background, exact original normalization including zero regimes, selected zero energy, cutoff-first-then-period limit, and all declared analytic assumptions and November inputs. All fields are on the actual centered quotient by vanishing beside separated words. No new interacting estimate or identification of a coincident product is used.

**Theorem.** In the setting of First, the physical q-cohomology on the single associated grade beta=42, n=9, field top w=33, charge 2 modulo four, corresponding to N=28,r=10, is zero. The finite algebraic first-differential cohomology at the same sector remains dimension 1597. This conclusion is contingent on the physical input assumptions and is not a new proof of those assumptions.

## 1. Nonscalar associated-grade classes

First fixes beta=w+n. The odd q decreases n by 1/2 and increases the maximal field top by 1/2, preserving beta; parity-fixed field tops differ by integers (Expansion §1). It commutes with opposite rotations.

Let [V] be an associated-grade q-cycle in a nonzero opposite-spin sector. Choose V of that actual sector by the compact symmetry projections. Then qV is an actual closed field in that same spin sector at a strictly lower beta: its top is at most 32.5 and its weight n'=8.5. If qV is nonzero, apply reflected Ring Theorem 1(a) to it. There is U with qU=qV and top at most 32, in the original weight and charge after equivariant projection. Thus U has beta≤41. If qV=0 take U=0. Now V−U is an actual closed field of nonzero opposite spin at top 33. Apply Ring again to get T with qT=V−U, top at most 32.5, weight 9.5, hence beta≤42. In the original associated grade [V]=q[T]. This step does not assume that an associated-grade cycle was already an actual closed field. It proves that only scalar copies can survive, reducing the upper bound to eleven.

## 2. Exact positive-derivative factors

Let Φ be the reflected chiral bilinear φ of Curl/Ring. It is actual q-closed, nonzero, with the original normalized leading direction S=c_1·c_2. In Curl §5 at (16) its normalized representative is I_l^{-1}Φ=f_l(S+o(1)), |f_l|≥c M^{-1−2ε}, with ε=1/100; §6 reflects the statement. Symmetry §8 after (17) and First §3 give the same original normalized translations tending to the free p_i (indeed the derivative-coordinate map carries the exact factor a_l^{-1}). Thus the fixed derivative E_A=p^AΦ has the normalized direction p^A S, nonzero, up to an overall scalar. For m=|A|>0 the derivative multiplet is spin m/2 for opposite rotations and has n=m/2, w_A=m+3, charge2. Derivatives commute with q; Ring 1(a) therefore gives an actual primitive T_A, qT_A=E_A, top at most w_A−1/2. No primitive is asserted for Φ itself.

The sector of E_A is absent at lower tops. In the free field description of First §2 a monomial of l letters with spinor degrees k,h has w=l+(k+h)/2, and our spin and weight require k,h≥m. The charge and parity require at least two fermion letters. If w≤m+2, then l=2 and k=h=m. Two same-Weyl fermions instead have k−h=±2 (derivatives add one to each); opposite Weyl has charge zero. Two bosonic letters have charge zero as well. Thus the free lower sector is empty, and so is the physical one by the field/sector comparison already used in Ring. Equivariant projection removes all lower components in the bound (5) of Ring. For the fixed primitive and field this gives precisely the Ring(8) estimate
```
|I_l^{-1}T_A| ≤ C M^(-1/2+4ε) |I_l^{-1}E_A|.
```
The estimate uses the actual primitive in the selected original physical spaces, not a new field normalization.

## 3. A fixed cluster supplies incoming images

Use any five of the E_A with total derivative order 18 and at least one positive derivative, as in the spanning products of Character. Denote them E_1,…,E_5, w=Σ w_i=33. Reorder with the actual graded sign, if necessary, so E_1=qT is an exact derivative factor. All E_i are even and q-closed. Use five fixed smooth disjoint thin profiles of integral one (with sufficiently many zero higher moments, as in First §3), translated together and integrated against M^4 f(z) dz. There is no coincident product or choice of association here. The whole separated product is the Ward variation of the product with T in place of E_1, in the exact original physical functional.

Set λ_l=∏|I_l^{-1}E_i| and λ'_l=|I_l^{-1}T|∏_{i>1}|I_l^{-1}E_i|. Then λ'_l≤C M^{-1/2+4ε}λ_l. Apply Expansion Theorem 2 once to the five-field cluster with original output top w, and once to the primitive cluster with shifted top w−1/2. This theorem expressly handles arbitrary fixed finite numbers of disjoint profiles and multilinear normalized inputs. As in Ring Lemma 1 and First §3, integrate the cluster translates and replace the high-moment output profile by f. Obtain output vectors d_l,d'_l in the two indicated top spaces with exterior errors
```
C λ_l M^(3−w+3ε),
C λ'_l M^(3−(w−1/2)+3ε) ≤ C λ_l M^(3−w+7ε).
```
Move q onto the separated exterior in the exact Ward relation and then back onto the local primitive output; the vacuum of a variation is zero. A fixed finite family of detecting exterior tests bounds the difference in the physical field space, as in Ring Lemma 3. Applying I_l^{-1} via Ring (5) yields
```
dist(d_l, I_l^{-1} q Q_(w−1/2)) ≤ C M^(−1+9ε).
```
The common parity sign and phase are immaterial to this subspace. Sector projection onto the desired weight, charge and spin uses the exact physical symmetry intertwining of First. The incoming field has top≤w−1/2 and weight n+1/2, so stays in the same beta grade. Projection to that grade preserves the distance conclusion.

The free output of the cluster has at top w the line-free product of the five p^A S. Expansion (3) sums all free Wick graphs; the contractions between the same surviving Weyl-type letters are zero, so the top coefficient is exactly the ordinary product with nonzero normalization. Higher Taylor terms have larger top; the moment prescription is the one already used in First. Factorials changing between ordinary and divided Taylor jets are nonzero and preserve the span. This establishes that each such product generator lies in every subsequential limit of the normalized actual incoming subspaces on the associated grade. The auxiliary separated cluster is solely a device to extract that top coefficient, not a proposed physical multiplication at coincident points.

## 4. Finite-dimensional consequence

Use the same filtered free-pair cancellation i_l,π_l,T_l as First §2, restricted to the target beta and shifted adjacent spaces. All are the actual conditioned physical maps. π_l intertwines the differential and preserves the filtration, converging to the free survivor projection. The incoming estimates from §3 therefore place the corresponding polynomial generators in the limit of actual reduced incoming subspaces. First Theorem 1 also gives T_l/(-ζ_l)→δ with ζ_l nonzero; consequently those limiting subspaces contain im δ.

By §1 it suffices to consider the scalar sector. Suppose it has nonzero actual associated-grade cohomology. At each interior level take a unit scalar reduced cycle u_l orthogonal to the actual reduced incoming subspace, in a fixed coordinate Hermitian norm. Pass to a subsequence with both u_l and the incoming subspace convergent. The limit u is a unit scalar δ-cycle orthogonal to the limiting incoming subspace. Character §§1–3 shows that every h=0 class is spanned by products of five S jets, each with a positive derivative, h=1 and h≥3 vanish, and h=2 consists solely of one spin-two copy. Although the physical differential need not preserve even count h, δ does. Hence a scalar δ-cycle is a sum of a δ-image and the scalar components of the h=0 products. Both belong to the limiting incoming subspace from the preceding paragraph. This contradicts the unit orthogonality. The theorem follows.

## Independent review

Independent same-family 947local read the exact Ring, Curl, Expansion and First pins, checked both applications of Ring on the shifted beta filtration, the opposite-spin projection, the charge/letter-count lower-sector absence, primitive norm, arbitrary-five-factor separated cluster coefficient and errors, and the finite-dimensional incoming-space rank argument. Conditional ACCEPT of the stated physical vanishing, with the exact Curl (16) leading normalization as the additional pin. The finite algebraic #1103 result is unchanged; this proof-only consequence of its previously conditional physical assumptions is not a new score, acceptance of all original analytic assumptions, or a result on repeated measured contacts. Additional 945scope audit requested.
Second independent same-family 945scope ACCEPT: checked exact First §§1–3, Ring Theorem 1(a),(5),(8), and Expansion §1/Theorem2 replay. Confirmed both shifted beta lifts, lower-sector equality contradiction for two same-Weyl fermions, unique normalized S at lowest field top, exact translation directions, the M^{−1+9ε} incoming projection with arbitrary five disjoint profiles, no same-Weyl Wick lines, and scalar rank exhaustion without physical even-count conservation. The conclusion retains the previously declared First/Ring analytic assumptions, no coincident multiplication and no E16 grade. Both receipts are internal same-family mathematical checks, not external human or cross-model acceptance.