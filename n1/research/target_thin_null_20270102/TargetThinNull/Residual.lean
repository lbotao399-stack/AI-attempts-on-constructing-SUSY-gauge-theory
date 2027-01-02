import TargetThinNull.Linear

/-! An unbounded scalar may be removed, provided both raw errors are measured against the same original vacuum. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def scalarTest (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) (q : Word X.R) (s : ℂ) (ε : ℝ) : Prop :=
  let v := vacuum (N m n) (β m n) c
  ‖integral X c β m n (extend D q) - s * integral X c β m n [(1,q)]‖ ≤ ε * ‖v‖ ∧
  ‖integral X c β m n D - s * v‖ ≤ ε * ‖v‖

theorem normalize {u v s z : ℂ} (nz : z ≠ 0) {ε : ℝ}
    (e : ‖u - s * v‖ ≤ ε * ‖z‖) : ‖u/z - s * (v/z)‖ ≤ ε := by
  rw [← mul_div_assoc,← sub_div,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr nz)).mpr e

theorem residual (hc : IsCutoff c)
    {D : SumOf X.R} {q : Word X.R} {s : ℂ} {ε : ℝ}
    (e : scalarTest X c β m n D q s ε) :
    ‖connected (X.value c β m n) D q‖ ≤ ε * (1 + ‖X.value c β m n q‖) := by
  have nv := vacuum_ne (N m n) (β m n) hc
  have a := normalize nv e.1
  have b := normalize nv e.2
  rw [one_Z,one_Z] at a
  simp only [applySum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul] at a
  rw [one_Z,div_self nv,mul_one] at b
  let F := X.value c β m n
  change ‖applySum F (extend D q) - applySum F D * F q‖ ≤ _
  rw [show applySum F (extend D q) - applySum F D * F q =
      (applySum F (extend D q) - s * F q) - (applySum F D - s) * F q by ring,
    mul_add,mul_one]
  refine (norm_sub_le ..).trans (add_le_add a ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

end
end TargetThinNull

#print axioms TargetThinNull.scalarTest
#print axioms TargetThinNull.normalize
#print axioms TargetThinNull.residual
