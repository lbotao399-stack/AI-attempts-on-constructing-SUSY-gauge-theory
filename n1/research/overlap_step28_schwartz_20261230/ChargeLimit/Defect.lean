import ChargeLimit.Measurements
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A bounded numerical test. When the test fails a finite batch
witnesses a strictly positive obstruction, even if all three fit
parameters are allowed to diverge. -/
noncomputable section
open Paper Set MeasureTheory
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily)

instance : Nonempty B.MomentBatch := ⟨⟨∅,by simp⟩⟩

def score (a : Measurements B) (s : B.MomentBatch) (q : RationalFit) : ℝ :=
  min 1 ‖readings B a s (rationalFit q)‖

def best (a : Measurements B) (s : B.MomentBatch) : ℝ := ⨅ q, score B a s q

def defect (a : Measurements B) : ℝ := ⨆ s, best B a s

lemma best_nonneg (a : Measurements B) (s : B.MomentBatch) : 0 ≤ best B a s :=
  le_ciInf (fun _ => le_min zero_le_one (norm_nonneg _))

lemma best_le (a : Measurements B) (s : B.MomentBatch) (q : RationalFit) :
    best B a s ≤ score B a s q := by
  apply ciInf_le
  exact ⟨0,forall_mem_range.mpr fun _ => le_min zero_le_one (norm_nonneg _)⟩

lemma best_one (a : Measurements B) (s : B.MomentBatch) : best B a s ≤ 1 :=
  (best_le B a s 0).trans (min_le_left ..)

lemma le_defect (a : Measurements B) (s : B.MomentBatch) : best B a s ≤ defect B a :=
  le_ciSup (f:=best B a) ⟨1,forall_mem_range.mpr (best_one B a)⟩ s

theorem defect_bounds (a : Measurements B) : 0 ≤ defect B a ∧ defect B a ≤ 1 :=
  ⟨(best_nonneg B a ⟨∅,by simp⟩).trans (le_defect B a _),ciSup_le (best_one B a)⟩

theorem defect_zero (a : Measurements B) : defect B a = 0 ↔ Passes B a := by
  constructor
  · intro h s ε hε
    have h₀ := (le_defect B a s).trans h.le
    obtain ⟨q,hq⟩ := exists_lt_of_ciInf_lt (h₀.trans_lt (lt_min one_pos hε))
    exact ⟨q,(min_lt_iff.mp hq).resolve_left
      (not_lt_of_ge (min_le_left ..)) |>.trans_le (min_le_right ..)⟩
  · intro h
    apply le_antisymm _ (defect_bounds B a).1
    apply ciSup_le
    intro s
    by_contra! hs
    obtain ⟨q,hq⟩ := h s _ hs
    exact hq.not_ge ((best_le B a s q).trans (min_le_right ..))

theorem witness {a : Measurements B} {r : ℝ} (h : r < defect B a) :
    ∃ s : B.MomentBatch, ∀ q : RationalFit, r < ‖readings B a s (rationalFit q)‖ := by
  obtain ⟨s,hs⟩ := exists_lt_of_lt_ciSup h
  exact ⟨s,fun q => (hs.trans_le (best_le B a s q)).trans_le (min_le_right ..)⟩

end ChargeLimit.Ordered
