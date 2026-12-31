import ChargeLimit.HeatGaps
import ChargeLimit.HeatResmear

/-! Products in the order of the slots, with the residual translation
between neighbors. The one-letter case has no intermediate factor. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

abbrev Rows (K : Flow E) := Paper.Field → Smeared K

namespace Rows
variable (A : Rows K)

def chain (e : ℝ) : {n : ℕ} → (Fin (n+1) → Paper.Field) → ComplexPoints (n+1) → EndOp E
  | 0, l, _ => (A (l 0)).point e
  | _+1, l, z => (A (l 0)).point e * K.act (gap e (z 0) (z (Fin.succ 0))) *
      chain e (fun i => l i.succ) (fun i => z i.succ)

theorem chain_diff (l : Fin (n+1) → Paper.Field) (h : Fits e z) :
    DifferentiableAt ℂ (A.chain e l) z := by
  induction n with
  | zero =>
    change DifferentiableAt ℂ (fun _ : ComplexPoints 1 => (A (l 0)).point e) z
    exact differentiableAt_const _
  | succ n ih =>
    let G (w : ComplexPoints (n+1+1)) := gap e (w 0) (w (Fin.succ 0))
    have hd : Differentiable ℂ G := by unfold G gap; fun_prop
    have hu := (K.holomorphic.differentiableAt (future_open.mem_nhds h.first)).comp z (hd z)
    have ht : Differentiable ℂ (fun w : ComplexPoints (n+1+1) => fun i : Fin (n+1) => w i.succ) :=
      by fun_prop
    exact ((differentiableAt_const ((A (l 0)).point e)).mul hu).mul
      ((ih (fun i => l i.succ) h.tail).comp z (ht z))

variable [CompleteSpace E]

theorem chain_bound (l : Fin (n+1) → Paper.Field) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ e z, Fits e z → ‖A.chain e l z‖ ≤ B * e⁻¹ ^ q := by
  induction n with
  | zero =>
    obtain ⟨q,B,hB,h⟩ := (A (l 0)).power
    exact ⟨q,B,hB,fun _ _ hz => h _ hz.1⟩
  | succ n ih =>
    obtain ⟨q,B,hB,h⟩ := (A (l 0)).power
    obtain ⟨p,C,hC,h'⟩ := ih (fun i => l i.succ)
    refine ⟨q+p,B*C,mul_nonneg hB hC,fun e z hz => ?_⟩
    have hu : ‖(A (l 0)).point e * K.act (gap e (z 0) (z (Fin.succ 0)))‖ ≤ B * e⁻¹ ^ q :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (K.contract _ hz.first)).trans (h _ hz.1))
    rw [chain]
    refine (norm_mul_le _ _).trans ((mul_le_mul hu (h' _ _ hz.tail) (norm_nonneg _)
      ((norm_nonneg _).trans hu)).trans_eq ?_)
    rw [pow_add]
    ring

theorem chain_heat (l : Fin (n+1) → Paper.Field) (he : 0 < e) (hs : 0 < s)
    (h : Fits (e+s) z) :
    A.chain (e+s) l z = K.act (tick s) * A.chain e l z * K.act (tick s) := by
  induction n with
  | zero => rw [chain,chain,(A (l 0)).compatibility he hs h.1.2,Flow.sand_zero]
  | succ n ih =>
    rw [chain,chain,(A (l 0)).compatibility he hs h.1.2,Flow.sand_zero,
      ih (fun i => l i.succ) h.tail,K.gap_join hs h.first]
    simp only [mul_assoc]

end Rows
end ChargeLimit.Heat
