import LatticeGap.FilledWeightThreeInvariant
import XuGap.ActualFiniteBerezinU01

/-! Concrete original weight 7/2 singlet curvature-spinor carrier. No
internal spin-pair contact: exactly one ordinary microscopic spin row.
The selected numerical column remains the actual supplied inverse matrices. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightSevenHalves
open FilledCentered
variable {n : ℕ} [NeZero n]

abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev CurrentIndex := Plane × Fin 4

def curvGen (ρ σ : Fin 4) (c : Fin 3) : Raw :=
  FreeAlgebra.ι ℂ (.curv [] ρ σ,c)
def spinGen (α : Fin 4) (c : Fin 3) : Raw :=
  FreeAlgebra.ι ℂ (.gluino [] α,c)
def pairRaw (ρ σ α : Fin 4) (c : Fin 3) : Raw :=
  word [(.curv [] ρ σ,c),(.gluino [] α,c)]
def currentRaw (q : CurrentIndex) : Raw :=
  ∑ c : Fin 3, pairRaw q.1.val.1 q.1.val.2 q.2 c

theorem pair_eq (ρ σ α : Fin 4) (c : Fin 3) :
    pairRaw ρ σ α c = curvGen ρ σ c * spinGen α c := by simp [pairRaw,word,curvGen,spinGen]

theorem curv_turn (u : SU2) (ρ σ : Fin 4) (c : Fin 3) :
    turn u (curvGen ρ σ c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • curvGen ρ σ b := by simp [turn,curvGen]

theorem spin_turn (u : SU2) (α : Fin 4) (c : Fin 3) :
    turn u (spinGen α c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • spinGen α b := by simp [turn,spinGen]

theorem current_invariant (u : SU2) (q : CurrentIndex) : turn u (currentRaw q) = currentRaw q := by
  simp only [currentRaw,map_sum,pair_eq,map_mul,curv_turn,spin_turn]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : Fin 3, ∑ b : Fin 3,
        (∑ x : Fin 3, (adjColor u x y : ℂ) * (adjColor u x b : ℂ)) •
          (curvGen q.1.val.1 q.1.val.2 b * spinGen q.2 y) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_smul]
    _ = _ := by simp [FilledWeightThreeInvariant.adjoint_columns,ite_smul,eq_comm]

theorem pair_mem (ρ σ α : Fin 4) (c : Fin 3) : pairRaw ρ σ α c ∈ rawDim 7 := by
  apply Submodule.subset_span
  refine ⟨[(.curv [] ρ σ,c),(.gluino [] α,c)],?_,?_,rfl⟩
  · simp
  · norm_num [wordWeight,Letter.weight]

theorem current_mem (q : CurrentIndex) : currentRaw q ∈ polyDim 7 := by
  refine ⟨?_,fun u => current_invariant u q⟩
  unfold currentRaw
  exact Submodule.sum_mem _ (fun c _ => pair_mem q.1.val.1 q.1.val.2 q.2 c)

/-- With precisely one spin slot, the actual contact-aware evaluation agrees
with the ordinary draft carrier, including full physical engineering weight. -/
theorem pair_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ α : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (pairRaw ρ σ α c) = polyAt a U x (pairRaw ρ σ α c) := by
  rw [pairRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_single,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha]
  norm_num
  rw [← Algebra.smul_def, ← smul_assoc, Complex.real_smul]

/-- Selected finite numerical coefficient vector of the actual lowest odd
column: same chronological matrix list, no separate current fit. -/
def orderedInverse (xs : List (Matrix CurrentIndex CurrentIndex ℂ)) : Matrix CurrentIndex CurrentIndex ℂ :=
  xs.reverse.prod

def selectedCoefficients (aN ar tN tr hN hr : ℝ)
    (xs : List (Matrix CurrentIndex CurrentIndex ℂ)) (v : CurrentIndex → ℂ) : CurrentIndex → ℂ :=
  ((((aN/ar)^(7/2:ℝ)*(tr*hr)/(tN*hN) : ℝ) : ℂ)) • (orderedInverse xs *ᵥ v)

def primaryRawCoefficients (aN ar tN tr hN hr : ℝ)
    (xs : List (Matrix CurrentIndex CurrentIndex ℂ)) (v : CurrentIndex → ℂ) : CurrentIndex → ℂ :=
  (((ar^(1/2:ℝ)*(aN/ar)^4*(tr*hr)/(tN*hN) : ℝ) : ℂ)) • (orderedInverse xs *ᵥ v)

theorem current_scale (aN ar : ℝ) (haN : 0 < aN) (har : 0 < ar) :
    ar^(1/2:ℝ)*(aN/ar)^4 = aN^(1/2:ℝ)*(aN/ar)^(7/2:ℝ) := by
  have hdiv : 0 < aN/ar := div_pos haN har
  rw [show (7/2:ℝ)=4+(-(1/2:ℝ)) by norm_num,Real.rpow_add hdiv,
    Real.rpow_neg hdiv.le (1/2:ℝ),Real.div_rpow haN.le har.le (1/2:ℝ)]
  norm_num
  have h1 : 0 < aN^(1/2:ℝ) := Real.rpow_pos_of_pos haN _
  have h2 : 0 < ar^(1/2:ℝ) := Real.rpow_pos_of_pos har _
  have hc : aN^(1/2:ℝ) * ((aN^(1/2:ℝ)/ar^(1/2:ℝ))⁻¹) = ar^(1/2:ℝ) := by
    field_simp
  calc
    _ = (aN/ar)^4 * (ar^(1/2:ℝ)) := by ring
    _ = (aN/ar)^4 * (aN^(1/2:ℝ) * ((aN^(1/2:ℝ)/ar^(1/2:ℝ))⁻¹)) := by rw [hc]
    _ = _ := by
      rw [inv_div]
      have hfour : (aN/ar)^(4:ℝ)=(aN/ar)^(4:ℕ) := by
        simpa using (Real.rpow_natCast (aN/ar) 4)
      rw [hfour]
      ring

theorem selectedCoeff_physical (aN ar tN tr hN hr : ℝ)
    (haN : 0 < aN) (har : 0 < ar)
    (xs : List (Matrix CurrentIndex CurrentIndex ℂ)) (v : CurrentIndex → ℂ) :
    primaryRawCoefficients aN ar tN tr hN hr xs v =
      ((aN^(1/2:ℝ) : ℝ):ℂ) • selectedCoefficients aN ar tN tr hN hr xs v := by
  unfold selectedCoefficients primaryRawCoefficients
  rw [smul_smul]
  congr 1
  exact_mod_cast (show ar^(1/2:ℝ)*(aN/ar)^4*(tr*hr)/(tN*hN) =
      aN^(1/2:ℝ)*((aN/ar)^(7/2:ℝ)*(tr*hr)/(tN*hN)) by
    rw [current_scale aN ar haN har]; ring)

def selectedRaw (z : CurrentIndex → ℂ) : Raw := ∑ q, z q • currentRaw q

theorem selected_mem (z : CurrentIndex → ℂ) : selectedRaw z ∈ polyDim 7 := by
  unfold selectedRaw
  exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (current_mem q))

theorem selected_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (z : CurrentIndex → ℂ) : centeredPolyAt a U x (selectedRaw z) = polyAt a U x (selectedRaw z) := by
  simp only [selectedRaw,currentRaw,map_sum,map_smul,pair_no_contact _ ha]

#print axioms pair_eq
#print axioms curv_turn
#print axioms spin_turn
#print axioms current_invariant
#print axioms pair_mem
#print axioms current_mem
#print axioms pair_no_contact
#print axioms current_scale
#print axioms selectedCoeff_physical
#print axioms selected_mem
#print axioms selected_no_contact
end LatticeGap.FilledWeightSevenHalves
end
