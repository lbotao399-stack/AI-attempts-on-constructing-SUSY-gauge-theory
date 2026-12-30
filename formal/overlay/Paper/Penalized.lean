import Paper.Discard
import Paper.SchurIndex

/-! # The same centered rows with a unit Gaussian penalty

Compare Center.identities and Center.integrate for the exact constraint.
The output spaces agree. The contacts are 2 here and 1 there. -/

namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (c : Lattice (N*3)) (U : GaugeField (N*3*2))

private lemma penalty_symmetry (r : Regular (fermionLinks U)) :
    let Q := blockGluino U
    let K := overlap c (fermionLinks U)+Qᵀ*Q
    Kᵀ*onSpin chargeConj=onSpin chargeConj*K ∧ star K*onSpin gammaFive=onSpin gammaFive*K := by
  intro Q K
  have w (S : Matrix (Fin 4) (Fin 4) ℂ) : Qᵀ*Q*onSpin S=onSpin S*(Qᵀ*Q) := by
    unfold Q
    rw [Matrix.mul_assoc,← blockGluino_spin,← Matrix.mul_assoc,transpose_spin,Matrix.mul_assoc]
  have e : star (Qᵀ*Q) = Qᵀ*Q := by
    unfold Q
    rw [← real,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  unfold K
  constructor
  · rw [transpose_add,transpose_mul,transpose_transpose,add_mul,mul_add,w,overlap_transpose _ _ r]
  · rw [star_add,e,add_mul,mul_add,w,hermitian _ _ r]

/-- The output kernel of the positive penalty, its contact and index. -/
theorem penalty_identities (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    let F := onSpin (N:=N) chargeConj
    let H := onSpin (N:=N) gammaFive
    let Q := blockGluino U
    let D := overlap c (fermionLinks U)
    let K := D+Qᵀ*Q
    let X := K⁻¹*Qᵀ
    let L := 1-Q*X
    Lᵀ*F=F*L ∧ star L*H=H*L ∧ H*L+L*H=2 • (L*H*(1+1)*L) ∧
    trace (H*(1-(1+1)*L))=latticeIndex c (fermionLinks U) ∧
    (∀ z, D *ᵥ z=0 → L *ᵥ (Q *ᵥ z)=0 ∧ X *ᵥ (Q *ᵥ z)=z) ∧
    (∀ y, L *ᵥ y=0 → D *ᵥ (X *ᵥ y)=0 ∧ Q *ᵥ (X *ᵥ y)=y) := by
  intro F H Q D K X L
  let C := onSpin (N:=N*3) chargeConj
  let G := onSpin (N:=N*3) gammaFive
  have u : IsUnit K.det := unit_of_gap K (by norm_num : (0:ℝ)<1/2^30) (penalty_gap c U h)
  have r := regular U h
  have a : Q*C=F*Q := (blockGluino_spin U _).symm
  have t : Qᵀ*F=C*Qᵀ := transpose_spin U _
  have g : Q*G=H*Q := (blockGluino_spin U _).symm
  have gt : Qᵀ*H=G*Qᵀ := transpose_spin U _
  have q : Q*Qᵀ=1 := orthonormal U
  have j : Gᵀ*C=C*G := by unfold G C; rw [spin_transpose,five_transpose,five_comm]
  have gw : G*D+D*G = 2 • (D*G*1*D) := by
    rw [mul_one]
    exact (step02 c (fermionLinks U) r).2.2.2.1
  obtain ⟨k,y⟩ := penalty_symmetry c U r
  obtain ⟨s,v⟩ := Split.symmetries Q K C G F H u k a t y g gt (real U)
  refine ⟨s,v,?_,?_,Split.modes D Q K rfl u⟩
  · simpa only [Matrix.mul_one,q] using Split.chiral D Q K G 1 H rfl u g gt gw
  · have z := Split.index C D G K Q 1 H field_unit u (overlap_transpose _ _ r) k j
      (by rw [transpose_one,one_mul,mul_one]) (by rw [one_mul,mul_one]) gw rfl g
    simpa only [latticeIndex,chiralGenerator,Matrix.one_mul,Matrix.mul_one,q] using z

/-- Integrate every output word in the coupled measure. -/
theorem penalty_integral (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    let C := onSpin (N:=N*3) chargeConj
    let F := onSpin (N:=N) chargeConj
    let Q := blockGluino U
    let D := overlap c (fermionLinks U)
    let K := D+Qᵀ*Q
    let L := 1-Q*(K⁻¹*Qᵀ)
    let z := berezin (gaussian (C*K))/massIntegral (N*3)
    0<z ∧ z^2=K.det ∧
    berezin (gaussian (C*D))/massIntegral (N*3)=z*(berezin (gaussian (F*L))/massIntegral N) ∧
    ∀ O : Grassmann N, berezinOn (gaussianOn (Split.joint C K F Q)*subst Split.right O) /
      berezinOn (gaussianOn (fromBlocks C 0 0 F))=z*(berezin (gaussian (F*L)*O)/massIntegral N) := by
  intro C F Q D K L z
  have g := penalty_gap c U h
  have u : IsUnit K.det := unit_of_gap K (by norm_num : (0:ℝ)<1/2^30) g
  obtain ⟨k,y⟩ := penalty_symmetry c U (regular U h)
  obtain ⟨p,s⟩ := normalized K (by norm_num : (0:ℝ)<1/2^30) g k y
  have a : Q*C=F*Q := (blockGluino_spin U _).symm
  exact ⟨p,s,Split.factor _ D _ _ _ field_unit charge_transpose field_unit charge_transpose rfl k a u,
    Split.observable _ _ _ _ field_unit charge_transpose field_unit charge_transpose k a u⟩

end
end Paper.Center
