import XuGap.WardTaperPfaffian

/-!
# Specialization to the two global chiral sources and to the physical vacuum
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
namespace XuGap.WardTaper

variable {n : ℕ}

def global (p m : ℝ) : Slot n → ℝ := channels (fun _ _ => p) (fun _ _ => m)

theorem global_paired (p m : ℝ) : paired (global (n := n) p m) :=
  paired_channels _ _

theorem chir_slots : (chir (n := n)) = diag (global 1 (-1)) := by
  ext ⟨x,i,c⟩ ⟨y,j,d⟩
  by_cases h : x=y ∧ c=d
  · obtain ⟨rfl,rfl⟩ := h
    fin_cases i <;> fin_cases j <;>
      norm_num [chir,liftSpin,gradingSpin,diag,global,channels,Matrix.diagonal_apply]
  · have hne : (x,i,c) ≠ (y,j,d) := by
      intro he
      cases he
      exact h ⟨rfl,rfl⟩
    rw [diag,Matrix.diagonal_apply_ne _ hne]
    simp [chir,liftSpin,h]

theorem global_source (p m : ℝ) : diag (global p m) = source n p m := by
  rw [source,weighted,chir_slots]
  ext i j
  by_cases he : i=j
  · subst j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
      diag,Matrix.diagonal_apply_eq,global,channels]
    split <;> push_cast <;> ring
  · simp [diag,he]

variable [NeZero n]
attribute [local instance] slot_nonzero

theorem global_weight (p m : ℝ) (U : Config n) :
    profilePf (global p m) U = weight U p m := by
  rw [profilePf,deform,global_source]
  rfl

theorem vacuum_norm {U : Config n} {β : ℝ} (hu : gaugeDensity β U ≠ 0) (m : ℝ) :
    ‖profilePf (fun _ => m) U‖ = ‖vacuum U m‖ := by
  have hm : (fun _ => m) = global (n := n) m m := by
    funext i
    simp [global,channels]
  rw [hm,global_weight,← Real.sqrt_sq (norm_nonneg (weight U m m)),← norm_pow,
    weight_square U hu, diagonal, ← Matrix.det_mul, ← majoranaMatrix,
    ← vacuum_square U hu, norm_pow, Real.sqrt_sq (norm_nonneg _)]

#print axioms XuGap.WardTaper.global
#print axioms XuGap.WardTaper.global_paired
#print axioms XuGap.WardTaper.chir_slots
#print axioms XuGap.WardTaper.global_source
#print axioms XuGap.WardTaper.global_weight
#print axioms XuGap.WardTaper.vacuum_norm

end XuGap.WardTaper
