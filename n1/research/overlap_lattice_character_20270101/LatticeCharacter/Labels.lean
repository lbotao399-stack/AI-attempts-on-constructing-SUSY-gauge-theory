import LatticeCharacter.Raw

/-! The phase acts on the classical quotient, preserving the given filtration. Adapted from the 4.19 draft in archive packet 121. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeCharacter

def phaseSmooth (Φ : Smooth) : Smooth where
  A := Φ.A
  A_smooth := Φ.A_smooth
  size := Φ.size
  ψ k α x := spinPhase α • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).const_smul _

theorem eval_quarter (Φ : Smooth) (P : Raw) :
    Φ.value (rawQuarter P) = (phaseSmooth Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | grade1 p =>
    rw [rawQuarter_gen,map_smul]
    refine Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ _).symm
    rw [show Φ.value (FreeAlgebra.ι ℂ p) = Φ.factor p from FreeAlgebra.lift_ι_apply _ _]
    obtain ⟨⟨ds,ρ,σ⟩ | ⟨ds,α⟩,a⟩ := p
    · exact one_smul _ _
    · change spinPhase α • ExteriorAlgebra.ι ℂ
        (fun k => Φ.covs ds (Φ.ψ k α) 0 a) =
        ExteriorAlgebra.ι ℂ fun k => Φ.covs ds
          (fun x => spinPhase α • Φ.ψ k α x) 0 a
      rw [← map_smul]
      congr 1
      funext k
      rw [covs_smul Φ _ (Φ.ψ_smooth k α)]; rfl
  | mul P Q h h' => rw [map_mul,map_mul,h,h',map_mul]
  | add P Q h h' => rw [map_add,map_add,h,h',map_add]

theorem rawQuarter_zero {P : Raw} (h : P ∈ classicalZero) :
    rawQuarter P ∈ classicalZero :=
  mem_zero.2 fun Φ => by rw [eval_quarter,mem_zero.1 h]

def cQuarter : Classical →ₗ[ℂ] Classical :=
  classicalZero.mapQ classicalZero rawQuarter.toLinearMap
    (fun _ h => rawQuarter_zero h)

theorem cQuarter_mk (P : Raw) :
    cQuarter (classicalZero.mkQ P) = classicalZero.mkQ (rawQuarter P) := rfl

theorem cQuarter_upTo {n : ℕ} {x : Classical} (h : x ∈ labelsUpTo n) :
    cQuarter x ∈ labelsUpTo n := by
  obtain ⟨P,hP,rfl⟩ := h
  exact ⟨rawQuarter P,rawQuarter_dim hP,rfl⟩

theorem cQuarter_labels {x : Classical} (h : x ∈ labels) : cQuarter x ∈ labels :=
  by
    have d : labels ≤ labels.comap cQuarter :=
      iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (cQuarter_upTo hx)
    exact d h

def lQuarter : Label →ₗ[ℂ] Label :=
  (cQuarter.comp labels.subtype).codRestrict labels fun V => cQuarter_labels V.2

theorem lQuarter_mk (V : Label) (P : Raw) (h : V.1 = classicalZero.mkQ P) :
    (lQuarter V).1 = classicalZero.mkQ (rawQuarter P) := by
  change cQuarter V.1 = _
  rw [h,cQuarter_mk]

theorem lQuarter_four (V : Label) :
    lQuarter (lQuarter (lQuarter (lQuarter V))) = V := by
  obtain ⟨P,h⟩ := exists_raw V
  exact Subtype.ext (by rw [lQuarter_mk _ _ (lQuarter_mk _ _ (lQuarter_mk _ _
    (lQuarter_mk V P h))),rawQuarter_four,h])

theorem lQuarter_dim (n : ℕ) (V : Label) (h : V ∈ Label.dim n) :
    lQuarter V ∈ Label.dim n := cQuarter_upTo h

end LatticeCharacter

#print axioms LatticeCharacter.eval_quarter
#print axioms LatticeCharacter.rawQuarter_zero
#print axioms LatticeCharacter.cQuarter_mk
#print axioms LatticeCharacter.cQuarter_upTo
#print axioms LatticeCharacter.cQuarter_labels
#print axioms LatticeCharacter.lQuarter_mk
#print axioms LatticeCharacter.lQuarter_four
#print axioms LatticeCharacter.lQuarter_dim
