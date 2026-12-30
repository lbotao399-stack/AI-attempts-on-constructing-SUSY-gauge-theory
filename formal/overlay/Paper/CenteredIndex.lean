import Paper.Discard
import Paper.ProjectedIndex
import Paper.CornerRotation

/-! # The axial identity on the smaller lattice

For the actual deterministic constraint there is no added contact.
The chiral relation and its trace have the original normalization.
Only the compressed fluctuation matrix is inverted. -/

namespace Paper.Center
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {N : ℕ+} (c : Lattice (N*3)) (U : GaugeField (N*3*2))

/-- Coarse chirality, fine index and the full kernel correspondence. -/
theorem identities (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    let F := onSpin (N:=N) chargeConj
    let H := onSpin (N:=N) gammaFive
    let Q := blockGluino U
    let B := 1-Qᵀ*Q
    let D := overlap c (fermionLinks U)
    let K := B*D*B+Qᵀ*Q
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    Q*X=(1 : FieldOp N) ∧ D*X=Qᵀ*L ∧ Lᵀ*F=F*L ∧ star L*H=H*L ∧
    H*L+L*H=2 • (L*H*L) ∧ trace (H*(1-L))=latticeIndex c (fermionLinks U) ∧
    (∀ z, D *ᵥ z=0 → L *ᵥ (Q *ᵥ z)=0 ∧ X *ᵥ (Q *ᵥ z)=z) ∧
    (∀ y, L *ᵥ y=0 → D *ᵥ (X *ᵥ y)=0 ∧ Q *ᵥ (X *ᵥ y)=y) := by
  intro F H Q B D K X L
  let C := onSpin (N:=N*3) chargeConj
  let G := onSpin (N:=N*3) gammaFive
  have u : IsUnit K.det := unit_of_gap K (by norm_num : (0:ℝ)<1/2^30) (integrate c U h).1
  have q : Q*Qᵀ=1 := orthonormal U
  have r := regular U h
  have a : Q*C=F*Q := (blockGluino_spin U _).symm
  have t : Qᵀ*F=C*Qᵀ := transpose_spin U _
  have g : Q*G=H*Q := (blockGluino_spin U _).symm
  have gt : Qᵀ*H=G*Qᵀ := transpose_spin U _
  have d : Dᵀ*C=C*D := overlap_transpose _ _ r
  have j : Gᵀ*C=C*G := by unfold G C; rw [spin_transpose,five_transpose,five_comm]
  have gw : G*D+D*G = 2 • (D*G*1*D) := by
    rw [mul_one]
    exact (step02 c (fermionLinks U) r).2.2.2.1
  obtain ⟨x,y,_⟩ := Compression.lift Q B D K q rfl rfl u
  obtain ⟨s,v⟩ := Compression.symmetries Q C D G F H X L x y (real U) a t g gt d (hermitian c U r)
  refine ⟨x,y,s,v,?_,?_,Compression.modes Q B D K q rfl rfl u⟩
  · simpa only [Matrix.mul_one,q] using Compression.chiral Q C D G 1 F H X L x y field_unit a t g gt d s gw
  · have z := Compression.index Q C D G 1 F H B K q rfl rfl u field_unit a t d j
      (by rw [transpose_one,one_mul,mul_one]) (by rw [one_mul,mul_one]) gw g
    simpa only [latticeIndex,chiralGenerator,Matrix.one_mul,Matrix.mul_one,q] using z

set_option maxHeartbeats 600000 in
/-- The actual averaged field, with no auxiliary field in the
observable, transforms with the fine Jacobian at every angle. -/
theorem rotation (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) (α : ℝ) :
    let C := onSpin (N:=N*3) chargeConj
    let F := onSpin (N:=N) chargeConj
    let H := onSpin (N:=N) gammaFive
    let Q := blockGluino U
    let B := 1-Qᵀ*Q
    let D := overlap c (fermionLinks U)
    let K := B*D*B+Qᵀ*Q
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    let V := NormedSpace.exp ((I*α) • (H*(1-L)))
    Vᵀ*(F*L)*V = F*L ∧ V.det = Complex.exp (I*α*latticeIndex c (fermionLinks U)) ∧
    ∀ O : Grassmann N, berezin (gaussian (C*D) * subst Q (subst V O)) =
      Complex.exp (I*α*latticeIndex c (fermionLinks U))*berezin (gaussian (C*D) * subst Q O) := by
  intro C F H Q B D K X L V
  obtain ⟨_,_,s,v,p,t,_⟩ := identities c U h
  have j : Hᵀ*F=F*H := by unfold H F; rw [spin_transpose,five_transpose,five_comm]
  have a : Vᵀ*(F*L)*V=F*L := by
    have k := Split.invariance F H L 1 s j (by simp) (by simp) (by simpa using p) (I*α)
    simpa only [one_mul] using k
  have e : (H*(1-L)).IsHermitian := by
    have y : star H=H := five_hermitian
    change star L*H=H*L at v
    change star _=_
    rw [star_mul,y,star_sub,star_one,sub_mul,one_mul,v,mul_sub,mul_one]
  have d : V.det=Complex.exp (I*α*latticeIndex c (fermionLinks U)) := by
    unfold V
    rw [exp_diagonalize _ e,← t]
  refine ⟨a,d,fun O => ?_⟩
  have i : ∀ O : Grassmann N, berezin (gaussian (C*D) * subst Q O)/massIntegral (N*3) =
      (berezin (gaussian (C*K))/massIntegral (N*3)) * (berezin (gaussian (F*L)*O)/massIntegral N) :=
    (integrate c U h).2.2.2
  have k := berezin_subst V (gaussianOn (F*L)*O)
  rw [map_mul,gaussian_subst,a,d] at k
  have f : massIntegral (N*3)≠0 := mass_ne
  apply (div_left_inj' f).mp
  rw [mul_div_assoc,i,i]
  change berezin (gaussian (F*L) * subst V O) =
    Complex.exp (I*α*latticeIndex c (fermionLinks U)) * berezin (gaussian (F*L)*O) at k
  rw [k,mul_div_assoc,mul_left_comm]

end
end Paper.Center
