# Exact literal gauge covariance of the fixed-reference normal mark

Status mathematical source audit and uncompiled Lean candidate; no scoring change.

Use precisely Paper.Target's fieldStrength and latticeField, with its fermion coordinate x at fineSite(x), and Paper.Gauge.rotate at these sites. Write R=adjoint(g(fineSite(x))). Paper.Step01.adjoint_spec, adjoint_real, adjoint_unitary show R is real orthogonal, with g sigma_b g^{-1}=sum_a R_ab sigma_a. Under the native fine gauge action, Paper.Gauge.plaquette_gauge gives U_p^g = g U_p g^{-1} at the same fine site. Cyclic trace and the inverse adjoint action give

    F_a(U^g) = sum_b R_ab F_b(U).

The inverse adjoint has entries (R^{-1})_{ba}=R_ab; this fixes the orientation (no source phase). Paper.Grassmann.subst(A)(gen i)=sum_j A_ij gen j. Therefore with the full site-spin-color column operator R_lit=rotate(g∘fineSite),

    latticeField(x,U^g,f) = subst(R_lit^T)(latticeField(x,U,f))

for each literal field f. In the strength case the coefficient of lambda_a after substitution is sum_b R_ab F_b. In the bilinear case every contracted color index contributes sum_a R_ba R_ca=delta_bc, while the charge matrix and chirality projector act only on spin and the scalar −6 is unchanged. Products of literal fields and actual scalar renormalization coefficients then obey the identical substitution because subst is an algebra homomorphism. No change of coordinate phase is made. The actual native group isomorphism Paper.Index.ofE maps gauge g U pointwise to gaugeTransform(ofE∘g)(ofE∘U), by multiplicativity and inverse. Its evaluation on the fermion site agrees with node_is.

In the paired native coordinates of the earlier fixed-reference packet set L_p = pairRow R_lit pairRow^{-1}. The pair labels make each partner and chirality sign act only on the two spin slots at a fixed site and color. Thus L_p is real orthogonal; it commutes with the signed contact matrix B (ΓJ in paired coordinates) and chirality. In particular L_p^T B L_p=B. This is exact even when the gauge rotation varies independently at every site. The raw-to-normal Wick map is linear, not multiplicative. WickNaturality.normal_natural applies to the above contact congruence, so the normal-ordered exterior polynomial obeys exactly the same transported column action on all generators. The contraction signs and ordered coincident contacts are unchanged.

For the physical good letters, before color/seam change the plus letter at i is pairSign(i)*put(partner(i)), and the minus letter is takeF(i). For a coefficient column v, the former is a creation linear in v after its signed partner permutation; the latter is removal of the conjugated coefficient column (removal is antilinear in its vector). The real onsite R_lit commutes with that spin-only partner permutation and with both chirality projections. Consequently conjugating both letters by Fock second quantization of the rotated one-body group sends v to L_p v, for both branches, with the same sign. After the actual old pair relabel and the combined T (native color basis and scalar opposite-to-native antiperiodic seam), the one-body relation is exactly

    T R_lit = tradew(g) T

where literal slots on the left are understood through PhysicalPort.sameSlot. Paper.Index.basis_turn gives this identity on each color block, and the scalar site seam commutes with both sides. This is the actual native Tulip.Tag.tradew one-body unitary at node, not a new gauge representation. The same conclusion follows after exact twist_create/remove on the physical Fock letters. Extending through the exterior good-letter homomorphism and the linear natural Wick map yields

    fineMark(latticeField(x,U^g,f))
      = twist(quantU(tradew(g))) fineMark(latticeField(x,U,f)).

The same holds for arbitrary finite products of the actual raw marks via the raw exterior hom, then the linear normal map (not as a product of separate fineMarks). Contacts delete paired occurrences, do not enlarge support. Each strength needs the actual four fine plaquette links; each bilinear is onsite with its scalar contact. Onsite gauge rotations preserve parity and operator support. This establishes the algebraic covariance underlying the proposed marked Envelope and Window.allObs registration. Actual native full theorem replay and the Env/Window registration themselves remain pending.
