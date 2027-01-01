import TargetBareClover.Corners
import TargetBareClover.Moment

/-! A single choice of colour detects every spin component, by varying the link rather than the test. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion
variable {i j : Fin 4}

theorem initial_root (U : Links) (i j k r : Fin 4) :
    first r 2 (evaluate U (rooted i j k true true)) =
    if k = r then signal 2 (face U i j true true) else 0 := by
  simp only [read_rooted,map_sum,map_smul,as_psi,first_psi,smul_eq_mul]
  by_cases e : k = r <;> simp [e]

theorem second_root (U : Links) (i j k : Fin 4) (b : Bool) :
    chiral b (evaluate U (rooted i j k true true)) = 0 := by
  cases b <;> simp [chiral,read_rooted,as_psi,second_psi]

theorem chiral_joint {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))
    (u v : Field → ℂ) (b : Bool) :
    chiral b (back x (joint x U u v)) =
      (u (.bilinear b) - v (.bilinear b)) * (if b then 2 else -2 : ℂ) := by
  rw [joint_read,Fintype.sum_eq_single (⟨.bilinear b,trivial⟩ : Index)]
  · simp only [reduce,forward,centered,chiral_bilinear,↓reduceIte,sub_mul]
  · rintro ⟨d | ⟨i,j,α⟩,h⟩ e
    · simp [Subtype.ext_iff] at e
      simp [forward,centered,chiral_bilinear,e]
    · simp only [forward,centered,second_root]
      cases b <;> simp [chiral,second_strength]

theorem first_joint {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))
    (u v : Field → ℂ) (ij : i < j) (α : Fin 4) (A B : ℂ)
    (hA : ∀ k l : Fin 4, k < l → signal 2 (face (seenLinks x U) k l true true) =
      if k = i ∧ l = j then A else 0)
    (hB : ∀ k l : Fin 4, k < l → clover (seenLinks x U) k l 2 =
      if k = i ∧ l = j then B else 0) :
    first α 2 (back x (joint x U u v)) =
      (u (.strength i j α) - u (.strength j i α)) * A -
      (v (.strength i j α) - v (.strength j i α)) * B := by
  rw [joint_read,Fintype.sum_eq_single (⟨.strength i j α,ij⟩ : Index)]
  · simp [reduce,forward,centered,initial_root,test_strength,hA i j ij,hB i j ij]
  · rintro ⟨b | ⟨k,l,r⟩,h⟩ e
    · simp [forward,centered,first_bilinear]
    · change k < l at h
      have d : ¬(k = i ∧ l = j ∧ r = α) := by
        rintro ⟨rfl,rfl,rfl⟩
        exact e rfl
      by_cases e₀ : r = α
      · have p : ¬ (k = i ∧ l = j) := fun s => d ⟨s.1,s.2,e₀⟩
        simp [forward,centered,initial_root,test_strength,hA k l h,hB k l h,p]
      · simp [forward,centered,initial_root,test_strength,e₀]

end
end TargetBareClover

#print axioms TargetBareClover.initial_root
#print axioms TargetBareClover.second_root
#print axioms TargetBareClover.chiral_joint
#print axioms TargetBareClover.first_joint
