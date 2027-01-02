import Paper.Transport
import Paper.GluinoGap

/-! # The actual centered gluino map

Step 6 uses three sites per coordinate. The labels 0,1,2 stand for
offsets 0,+1,-1 from the center. The blocks are disjoint even at the
periodic seam. Each color transport has coefficient 1/9. -/

namespace Paper.Center
open Matrix
noncomputable section
variable {N : ℕ+}

/-- Coordinates in the half-open cell. -/
lemma value (x : Lattice N) (d : Fin 4 → Fin 3) (i : Fin 4) :
    (cellSite x d i).val=3*(x i).val+(d i+1).val := by
  have e : (3*(x i).val+1+shift (d i) : ℤ)=↑(3*(x i).val+(d i+1).val : ℕ) := by
    generalize d i=l
    fin_cases l <;> norm_num [shift,Fin.val_add]
    omega
  rw [cellSite,e,Int.cast_natCast]
  apply ZMod.val_cast_of_lt
  change _ < N.val*3
  have := ZMod.val_lt (x i)
  have := (d i+1).isLt
  omega

lemma coordinates (x y : Lattice N) (d e : Fin 4 → Fin 3) :
    cellSite x d=cellSite y e ↔ x=y ∧ d=e := by
  refine ⟨fun h => ?_,fun p => by rw [p.1,p.2]⟩
  have a (i : Fin 4) : (x i).val=(y i).val ∧ (d i+1).val=(e i+1).val := by
    have r := value x d i
    rw [h,value] at r
    have := (d i+1).isLt
    have := (e i+1).isLt
    omega
  haveI : NeZero N.val := ⟨N.ne_zero⟩
  exact ⟨funext fun i => ZMod.val_injective _ (a i).1,
    funext fun i => add_right_cancel (Fin.ext (a i).2)⟩

/-- Partition the matter lattice into cells. -/
def sites (N : ℕ+) : (Lattice N × (Fin 4 → Fin 3)) ≃ Lattice (N*3) :=
  Equiv.ofBijective (fun p => cellSite p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨?_,?_⟩
      · rintro ⟨x,d⟩ ⟨y,e⟩ h
        obtain ⟨rfl,rfl⟩ := (coordinates x y d e).mp h
        rfl
      · simp only [Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
        rw [← mul_pow]
        rfl))

lemma sum {E : Type} [AddCommMonoid E] (f : Lattice (N*3) → E) :
    ∑ y, f y = ∑ x : Lattice N, ∑ d, f (cellSite x d) := by
  rw [← Equiv.sum_comp (sites N) f,Fintype.sum_prod_type]
  rfl

variable (U : GaugeField (N*3*2))

lemma transport_entry (x y : Lattice N) (d : Fin 4 → Fin 3) :
    cellTransport U x (cellSite y d) = if y=x then
      (1/9 : ℂ) • adjoint (transport U (centerSite (fineSite x)) (toCell 2 d)) else 0 := by
  unfold cellTransport
  simp only [coordinates]
  by_cases h : y=x <;> simp [h]

lemma real : (blockGluino U)ᴴ = (blockGluino U)ᵀ := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  obtain ⟨⟨z,d⟩,rfl⟩ := (sites N).surjective x
  change star (blockGluino U (y,t,j) (cellSite z d,s,i)) = blockGluino U (y,t,j) (cellSite z d,s,i)
  by_cases h : z=y <;> by_cases a : t=s <;> simp [blockGluino,transport_entry,h,a,Matrix.one_apply]
  have r (g : SU2) : (starRingEnd ℂ) (adjoint g j i) = adjoint g j i := adjoint_real g j i
  exact r _

/-- Matrix product with a row evaluated on the actual centered cells. -/
lemma row (x : Lattice N) (s : Fin 4) (i : Fin 3) (v : Component (N*3) → ℂ) :
    (blockGluino U *ᵥ v) (x,s,i) =
      (1/9 : ℂ) * ∑ d, ∑ k,
        adjoint (transport U (centerSite (fineSite x)) (toCell 2 d)) i k*v (cellSite x d,s,k) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,sum]
  simp only [Fintype.sum_prod_type,blockGluino,of_apply,transport_entry]
  rw [Finset.sum_eq_single x]
  · simp [Matrix.one_apply,Finset.mul_sum,mul_assoc]
  · intro y _ h
    simp [h]
  · simp

/-- The rows are orthonormal for every gauge background. This is
the centered row of Step 6 without the antiperiodic signs. -/
theorem orthonormal : blockGluino U * (blockGluino U)ᵀ = 1 := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  rw [← real]
  let v := fun p => star (blockGluino U (y,t,j) p)
  change (blockGluino U *ᵥ v) (x,s,i)=(1 : FieldOp N) (x,s,i) (y,t,j)
  rw [row]
  by_cases h : x=y
  · subst y
    by_cases a : s=t
    · subst t
      have u (d : Fin 4 → Fin 3) :
          (∑ k, adjoint (transport U (centerSite (fineSite x)) (toCell 2 d)) i k*v (cellSite x d,s,k)) =
          (1/9:ℂ)*(1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
        have g := mem_unitaryGroup_iff.mp (adjoint_unitary (transport U (centerSite (fineSite x)) (toCell 2 d)))
        rw [← g,mul_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have nine : (starRingEnd ℂ) 9=9 := map_ofNat _ _
        simp [v,blockGluino,transport_entry,Matrix.star_apply,nine,mul_left_comm]
      simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      by_cases l : i=j <;> norm_num [l,Matrix.one_apply]
    · simp [v,blockGluino,Matrix.one_apply,a,Ne.symm a]
  · simp [v,blockGluino,Matrix.one_apply,h,transport_entry]

end
end Paper.Center
