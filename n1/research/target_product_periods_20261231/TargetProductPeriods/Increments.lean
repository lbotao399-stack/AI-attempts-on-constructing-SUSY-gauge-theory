import TargetProductReadings.Mixed
import TargetProductReadings.ProductBaire

/-! A continuous bound for the effect of changing the tuple of tests on a controlled row. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

def nonemptyFaces (k : ℕ) := (Finset.univ : Finset (Fin k)).powerset.erase ∅

def face (u v : Factors k) (t : Finset (Fin k)) := corner u (u - v) t

theorem expansion (u v : Factors k) :
    Boundary.tensor v - Boundary.tensor u =
      ∑ t ∈ nonemptyFaces k, ((-1:ℂ)^t.card) • Boundary.tensor (face u v t) := by
  have he := corners u (u-v)
  have hem : corner u (u-v) ∅ = u := by ext1; simp [corner]
  rw [sub_sub_cancel,← Finset.add_sum_erase _ _
    (Finset.mem_powerset.mpr (Finset.empty_subset _)),hem,Finset.card_empty,pow_zero,one_smul] at he
  exact sub_eq_iff_eq_add'.mpr he

def changeBound (B : ℝ) (s : Fin k → Orders) (u v : Inputs D) :=
  ∑ t ∈ nonemptyFaces k, B * ∏ i, gauge (s i) (face (vals u) (vals v) t i)

theorem face_inside (h : Separated D) (u v : Inputs D) (t : Finset (Fin k)) :
    InBox (face (vals u) (vals v) t) D := by
  intro i
  by_cases hi : i ∈ t
  · simp only [face,corner,if_pos hi,Pi.sub_apply]
    exact tsupport_sub_subset (h.compact i).isClosed (u i).property (v i).property
  · simp only [face,corner,if_neg hi]
    exact (u i).property

theorem change_continuous (B : ℝ) (s : Fin k → Orders) (u : Inputs D) :
    Continuous (changeBound B s u) := by
  unfold changeBound
  refine continuous_finsetSum _ fun t _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (gauge_continuous (s i)).comp ?_)
  by_cases hi : i ∈ t
  · simp only [face,corner,if_pos hi,Pi.sub_apply,vals]
    exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply i))
  · simp only [face,corner,if_neg hi]
    exact continuous_const

theorem change_self (B : ℝ) (s : Fin k → Orders) (u : Inputs D) :
    changeBound B s u u = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp ht).1
  refine mul_eq_zero_of_right B (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp [face,corner,hi]

end
end TargetReconstruction.UniformOrder
