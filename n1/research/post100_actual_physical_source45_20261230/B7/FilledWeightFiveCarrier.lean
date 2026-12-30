import LatticeGap.FilledWeightFiveDistinctDirections
/-! Actual w5 bare carrier contacts: two spin rows of total derivative
degree two, and one-curvature two-distinct-color spin rows. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFive
open FilledCentered
variable {n : ℕ} [NeZero n]

def pairRaw (ds es : List (Fin 4)) (α β : Fin 4) (c : Fin 3) : Raw :=
  word [(.gluino ds α,c),(.gluino es β,c)]

theorem pair_contact_read (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ds es : List (Fin 4)) (hde : ds.length + es.length = 2) (α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (pairRaw ds es α β c) =
      polyAt a U x (pairRaw ds es α β c) +
        algebraMap ℂ (Obs n) (((a ^ (-(5:ℝ)) : ℝ):ℂ) *
          fineContact (spinDiffs U ds (x,α,c)) (spinDiffs U es (x,β,c))) := by
  rw [pairRaw,centeredPolyAt_monomial]
  have hw : wordWeight [(.gluino ds α,c),(.gluino es β,c)] = 10 := by
    simp [wordWeight,Letter.weight]
    omega
  simp [centeredWordAt,hw,gaugeFactor,spinFactor,Letter.weight,word,polyAt,factorAt,
    ordinaryCentered_pair,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  have hh : (ds.length : ℝ) + (es.length : ℝ) = 2 := by exact_mod_cast hde
  rw [← Real.rpow_add ha]
  have he : (-(2 * (es.length : ℝ)) + -3)/2 + (-(2 * (ds.length : ℝ)) + -3)/2 = (-5:ℝ) := by linarith
  rw [he]
  norm_num
  rw [Algebra.smul_def]
  rfl

def secondRaw (μ ν α β : Fin 4) (c : Fin 3) : Raw :=
  pairRaw [] [μ,ν] α β c
def gradRaw (μ ν α β : Fin 4) (c : Fin 3) : Raw :=
  pairRaw [μ] [ν] α β c

theorem second_contact (hn : 2 < n) (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (μ ν α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (secondRaw μ ν α β c) =
      polyAt a U x (secondRaw μ ν α β c) +
        algebraMap ℂ (Obs n) (((a ^ (-(5:ℝ)) : ℝ):ℂ) *
          (if μ=ν then -(1/2:ℂ)*(-chargeSpin α β) else 0)) := by
  unfold secondRaw
  rw [pair_contact_read a ha U x [] [μ,ν] (by simp)]
  congr 2
  simp only [spinDiffs,List.foldr_nil,List.foldr_cons,mul_one]
  by_cases h : μ=ν
  · subst ν
    rw [backtrack_unit_contact hn U μ (x,α,c) (x,β,c) rfl]
    simp [charge,liftSpin]
  · rw [mixed_unit_contact_zero (by omega) U μ ν h (x,α,c) (x,β,c) rfl,if_neg h]

theorem grad_contact (hn : 2 < n) (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (μ ν α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (gradRaw μ ν α β c) =
      polyAt a U x (gradRaw μ ν α β c) +
        algebraMap ℂ (Obs n) (((a ^ (-(5:ℝ)) : ℝ):ℂ) *
          (if μ=ν then (1/2:ℂ)*(-chargeSpin α β) else 0)) := by
  unfold gradRaw
  rw [pair_contact_read a ha U x [μ] [ν] (by simp)]
  congr 2
  simp only [spinDiffs,List.foldr_nil,List.foldr_cons,mul_one]
  by_cases h : μ=ν
  · subst ν
    rw [same_dir_contact hn U μ (x,α,c) (x,β,c) rfl]
    simp [charge,liftSpin]
  · rw [different_dir_contact_zero (by omega) U μ ν h (x,α,c) (x,β,c) rfl,if_neg h]

def fdfRaw (ρ σ ξ ν μ : Fin 4) (c : Fin 3) : Raw :=
  word [(.curv [] ρ σ,c),(.curv [μ] ξ ν,c)]
def fllRaw (ρ σ α β : Fin 4) (a c d : Fin 3) : Raw :=
  word [(.curv [] ρ σ,a),(.gluino [] α,c),(.gluino [] β,d)]

theorem fdf_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ ξ ν μ : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (fdfRaw ρ σ ξ ν μ c) = polyAt a U x (fdfRaw ρ σ ξ ν μ c) := by
  rw [fdfRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_empty,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha]
  norm_num
  rw [← map_mul, Algebra.algebraMap_eq_smul_one]
  rw [← smul_assoc, Complex.real_smul]

theorem fll_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ α β : Fin 4) (b c d : Fin 3) (h : c≠d) :
    centeredPolyAt a U x (fllRaw ρ σ α β b c d) = polyAt a U x (fllRaw ρ σ α β b c d) := by
  rw [fllRaw,centeredPolyAt_monomial]
  have hc := FilledWeightNineHalves.unit_contact_different_color x α β c d h
  simp only [FilledWeightThree.unitRow] at hc
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_pair,hc,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha,← Real.rpow_add ha]
  norm_num
  rw [← Algebra.smul_def, ← smul_assoc, Complex.real_smul]

#print axioms pair_contact_read
#print axioms second_contact
#print axioms grad_contact
#print axioms fdf_no_contact
#print axioms fll_no_contact
end LatticeGap.FilledWeightFive
end
