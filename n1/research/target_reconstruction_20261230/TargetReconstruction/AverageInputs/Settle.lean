import TargetReconstruction.AverageInputs.SettleMean
import TargetReconstruction.AverageInputs.SettleSubsequence

/-! # From the doubled word estimate to convergence in almost every sector -/

namespace TargetReconstruction.Average
open Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

namespace Settle
variable {S : Type} [MeasurableSpace S] {P : Measure S}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}

/-- The right factor of a doubled word is decreasing. -/
theorem decreasing {w m : Word V} (hm : Doubled o w m) : Decreasing w := by
  obtain ⟨_, u, _, _, _, rfl, hd⟩ := hm
  exact ⟨fun e he => hd.1 e (List.mem_append_right u he), (List.pairwise_append.mp hd.2).2.1⟩

/-- Expanding the squared error makes the cross term linear in the sector value. -/
theorem expansion (x a : ℂ) :
    ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * (conj a * x).re + ‖a‖ ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
  ring

/-- An integrable majorant for the square gives a bound on the mean square error. -/
theorem error_bound [IsProbabilityMeasure P] {X Y : S → ℂ} (a : ℂ)
    (hX : Integrable X P) (hY : Integrable Y P) (h : ∀ s, ‖X s‖ ^ 2 ≤ (Y s).re) :
    Integrable (fun s => ‖X s - a‖ ^ 2) P ∧
    (∫ s, ‖X s - a‖ ^ 2 ∂P) ≤ (∫ s, Y s ∂P).re - 2 * (conj a * ∫ s, X s ∂P).re + ‖a‖ ^ 2 := by
  let b := fun s => (Y s).re - 2 * (conj a * X s).re + ‖a‖ ^ 2
  have hZ := hX.const_mul (conj a)
  have hC : Integrable (fun s => 2 * (conj a * X s).re) P := hZ.re.const_mul 2
  have hR : Integrable (fun s => (Y s).re) P := hY.re
  have hD : Integrable (fun s => (Y s).re - 2 * (conj a * X s).re) P := hR.sub hC
  have hb : Integrable b P := hD.add (integrable_const _)
  have hle (s) : ‖X s - a‖ ^ 2 ≤ b s := by
    rw [expansion]
    unfold b
    linarith only [h s]
  have hi : Integrable (fun s => ‖X s - a‖ ^ 2) P :=
    hb.mono_nonneg ((hX.sub (integrable_const a)).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hle)
  refine ⟨hi, (integral_mono hi hb hle).trans_eq ?_⟩
  have hy : (∫ s, (Y s).re ∂P) = (∫ s, Y s ∂P).re := integral_re hY
  have hz : (∫ s, (conj a * X s).re ∂P) = (conj a * ∫ s, X s ∂P).re := by
    rw [← integral_const_mul]
    exact integral_re hZ
  unfold b
  rw [integral_add hD (integrable_const (‖a‖ ^ 2)), integral_sub hR hC,
    integral_const_mul, hy, hz, integral_const, probReal_univ, one_smul]

variable {G : Points V} {T : Theory V} {hT : Wightman o T} {F : S → Theory V}

/-- The doubled correlation bounds the mean square error for each admissible word. -/
theorem word_bound (sq : SquareNode) (mean : MeanNode) (hc : Continues T G)
    (dec : Decomposes o T hT P F) (a : ℂ) {w m : Word V} (hm : Doubled o w m) :
    Integrable (fun s => ‖seenValue (F s) w - a‖ ^ 2) P ∧
    (∫ s, ‖seenValue (F s) w - a‖ ^ 2 ∂P) ≤
      (value G m).re - 2 * (conj a * value G w).re + ‖a‖ ^ 2 := by
  letI := dec.prob
  have hav := mean V o G T hT hc S P F dec
  obtain ⟨hX, ex⟩ := hav w (decreasing hm)
  obtain ⟨hY, ey⟩ := hav m (by obtain ⟨_, _, _, _, _, _, h⟩ := hm; exact h)
  rw [← ex, ← ey]
  exact error_bound a hX hY fun s => sq V o (F s) (dec.wightman s) (dec.regular s) w m hm

/-- For a settling sequence the mean square error is eventually integrable and tends to zero. -/
theorem mean_square (sq : SquareNode) (mean : MeanNode) (hc : Continues T G)
    (dec : Decomposes o T hT P F) {w : ℕ → Word V} {a : ℂ} (hw : Settles o G w a) :
    (∀ᶠ n in atTop, Integrable (fun s => ‖seenValue (F s) (w n) - a‖ ^ 2) P) ∧
    Tendsto (fun n => ∫ s, ‖seenValue (F s) (w n) - a‖ ^ 2 ∂P) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hw.square 1 one_pos] with n hn
    obtain ⟨m, hm, _⟩ := hn
    exact (word_bound sq mean hc dec a hm).1
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun s => sq_nonneg _), ?_⟩
  intro ε hε
  have ht : Tendsto (fun n => (conj a * value G (w n)).re) atTop (𝓝 (‖a‖ ^ 2)) := by
    have he : (conj a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq]
    rw [← he]
    exact Complex.continuous_re.continuousAt.tendsto.comp (hw.mean.const_mul (conj a))
  filter_upwards [hw.square (ε / 2) (half_pos hε),
    ht.eventually_const_lt (show ‖a‖ ^ 2 - ε / 4 < ‖a‖ ^ 2 by linarith)] with n hn hl
  obtain ⟨m, hm, hle⟩ := hn
  exact (word_bound sq mean hc dec a hm).2.trans_lt (by linarith)

end Settle

/-- The sector square and mean bounds give a common almost everywhere convergent subsequence. -/
theorem settleNode_of : SquareNode → MeanNode → SettleNode := by
  intro sq mean V _ _ o G T hT hc S _ P F dec ι _ w a hw
  exact Settle.simultaneous (fun i n s => seenValue (F s) (w i n)) a
    fun i => Settle.mean_square sq mean hc dec (hw i)

end
end TargetReconstruction.Average
