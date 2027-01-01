import ChargeLimit.AliasWave

/-! Boundary and midpoint equations on the axial fine direction of a single parity sector. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

lemma denominator (ht : 0 < t) (hr : 0 ≤ r) : 0 < den t r := by unfold den; positivity

lemma even_line (h : Wave j t f) (x : Sites N) (r : ℝ) :
    (2+r) * line j r f x false - line j r f x true - line j r f (x-unitStep j) true =
      den t r * f x := by
  simp only [line,Bool.false_eq_true,if_false,if_true,den]
  rw [sub_add_cancel]
  linarith only [h.equation x]

lemma odd_line (j : Fin 4) (f : Scalar N) (x : Sites N) (r : ℝ) :
    (2+r) * line j r f x true - line j r f (x+unitStep j) false - line j r f x false = 0 := by
  simp only [line,Bool.false_eq_true,if_false,if_true]
  ring

lemma along (F : Frame i j k l) (h : Wave j t f) (hr : 0 ≤ gap s u) (x : Sites N) (b : Bit) :
    let v := sector j k l t s u f
    (2 + gap s u) * v (node x b) - v (node x b + unitStep j) - v (node x b - unitStep j) =
      if b j then 0 else parity k l s u b * f x := by
  have hlo : parity k l s u (lo b j) = parity k l s u b := by
    simp [parity,lo_ne F.jk.symm,lo_ne F.jl.symm]
  have hhi : parity k l s u (hi b j) = parity k l s u b := by
    simp [parity,hi_ne F.jk.symm,hi_ne F.jl.symm]
  dsimp only
  cases hb : b j with
  | false =>
    rw [Whitney.step_lo _ hb,prev_lo _ hb,section_eq,section_eq,section_eq,hb,hhi,hi_self,if_neg (by decide)]
    have he := congrArg (fun z => parity k l s u b * z / den t (gap s u)) (even_line h x (gap s u))
    rw [← mul_assoc,mul_right_comm _ (den _ _),mul_div_cancel_right₀ _ (denominator h.pos hr).ne'] at he
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  | true =>
    rw [Whitney.step_hi _ hb,prev_hi _ hb,section_eq,section_eq,section_eq,hb,hlo,lo_self,if_pos rfl]
    have he := congrArg (fun z => parity k l s u b * z / den t (gap s u)) (odd_line j f x (gap s u))
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]

end ChargeLimit.AxialSchur
