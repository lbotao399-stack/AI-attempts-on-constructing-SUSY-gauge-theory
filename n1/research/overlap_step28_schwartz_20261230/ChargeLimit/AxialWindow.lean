import Paper.Step24
import ChargeLimit.AxialModel
import ChargeLimit.CutoffPartition

/-! Simultaneous realization of the cutoff, positivity of the
oriented partition function, and the all-order axial selection rule.
Choose one cutoff before varying the volume or the coupling. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator ContDiff SchwartzMap
namespace ChargeLimit.Finite
open Ordered

theorem narrow_cutoff {ε : ℝ} (he : 0 < ε) :
    ∃ c : SU2 → ℝ, IsCutoff c ∧ Narrow c ε := by
  let δ : ℝ := min ε (1/1000)
  have hd : 0 < δ := lt_min he (by norm_num)
  let f : ℝ → ℝ := fun t => expNegInvGlue (δ^4 - (2-t)^2)
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_const.sub contDiff_id).pow 2))
  let c := fun g : SU2 => f (trace g.val).re
  have hn : Narrow c δ := by
    intro g hg
    have ht : 0 < δ^4 - (2 - (trace g.val).re)^2 := by
      by_contra! h
      exact hg (expNegInvGlue.zero_of_nonpos h)
    have hb : ‖g.val - 1‖^4 < δ^4 := by
      rw [show 4 = 2 * 2 by decide,pow_mul,size_trace,sq_abs]
      exact sub_pos.mp ht
    exact le_of_not_gt fun hs => hb.not_ge (pow_le_pow_left₀ hd.le hs.le 4)
  refine ⟨c,⟨⟨f,hf,fun _ => rfl⟩,fun _ => expNegInvGlue.nonneg _,?_,
    fun g hg => (hn g hg).trans (min_le_right _ _)⟩,
    fun g hg => (hn g hg).trans (min_le_left _ _)⟩
  apply expNegInvGlue.pos_of_pos
  change 0 < δ^4 - (2 - (trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re)^2
  rw [trace_one]
  norm_num
  positivity

theorem uniform_window :
    ∃ (B : ℕ+) (c : SU2 → ℝ), IsCutoff c ∧ ∀ M : ℕ+, IndexWindow (M*2*B) c := by
  obtain ⟨B₀,hB⟩ := windows
  let B : ℕ+ := ⟨B₀+1,Nat.succ_pos _⟩
  obtain ⟨ε,he,hε⟩ := hB B (Nat.le_succ _)
  obtain ⟨c,hc,hn⟩ := narrow_cutoff he
  exact ⟨B,c,hc,hε c hn⟩

theorem lattice_selection :
    ∃ (B : ℕ+) (c : SU2 → ℝ), IsCutoff c ∧ ∀ (M : ℕ+) (β : ℝ),
      latticeIntegral (N:=M*2*B) β c (fun _ => 1) ≠ 0 ∧
      ∀ (k : ℕ) (Z : MatrixZ) (l : Fin k → Paper.Field) (a : ℝ) (f : 𝓢(Points k,ℂ)),
      TimeOrdered f →
        latticeCorrelation (N:=M*2*B) a β c (rotate Z) l f =
          latticeCorrelation (N:=M*2*B) a β c Z l f ∧
        ((∀ i, EigenRow Z (l i)) → (∏ i, phase (l i)) ≠ 1 →
          latticeCorrelation (N:=M*2*B) a β c Z l f = 0) ∧
        (Graded Z → (∀ i, ¬ (l i).fermionic) → Odd k →
          latticeCorrelation (N:=M*2*B) a β c Z l f = 0) := by
  obtain ⟨B,c,hc,hm⟩ := uniform_window
  refine ⟨B,c,hc,fun M β => ⟨denominator_ne β hc,?_⟩⟩
  intro k Z l a f hf
  have ha := (hm M).axial β
  exact ⟨ha.symmetry Z l a hf,fun he hn => ha.selection he hn a hf,
    fun hz hl hk => ha.odd_bilinears hz hl hk a hf⟩

end ChargeLimit.Finite
