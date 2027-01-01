import ChargeLimit.AliasTrial

/-! Exactly two anchor sites per cell survive the transverse character sum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}

lemma live_iff (F : Frame i j k l) (b : Bit) :
    live j k l b ↔ b = root ∨ b = hi root i := by
  constructor
  · rintro ⟨hj,hk,hl⟩
    cases hb : b i with
    | false =>
      left
      funext a
      rcases F.exhaust a with rfl|rfl|rfl|rfl
      · exact hb
      · exact hj
      · exact hk
      · exact hl
    | true =>
      right
      funext a
      rcases F.exhaust a with rfl|rfl|rfl|rfl
      · exact hb.trans (hi_self _ _).symm
      · rw [hj,hi_ne F.ij.symm]; rfl
      · rw [hk,hi_ne F.ik.symm]; rfl
      · rw [hl,hi_ne F.il.symm]; rfl
  rintro (rfl|rfl)
  · exact ⟨rfl,rfl,rfl⟩
  simp [live,hi_ne F.ij.symm,hi_ne F.ik.symm,hi_ne F.il.symm,root]

lemma live_sum (F : Frame i j k l) (a : Bit → ℝ) :
    ∑ b, (if live j k l b then a b else 0) = a root + a (hi root i) := by
  have hn : root ≠ hi root i := by
    intro he
    have he' := congrFun he i
    rw [hi_self] at he'
    contradiction
  have he : Finset.univ.filter (live j k l) = {root,hi root i} := by
    ext b
    simp [live_iff F]
  rw [← Finset.sum_filter,he,Finset.sum_pair hn]

lemma source_dot (F : Frame i j k l) (h : Wave j t f) (V : Edges (N*2)) :
    dot (V i) (lap (trial j k l t f)) = ratio t * t * dot (down V i) f := by
  rw [dot,dot,Whitney.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [lap_trial F h,mul_ite,mul_zero]
  rw [live_sum F,← Whitney.step_lo x (show root i = false from rfl),Whitney.at_root,
    Whitney.down_formula]
  ring

end ChargeLimit.AxialSchur
