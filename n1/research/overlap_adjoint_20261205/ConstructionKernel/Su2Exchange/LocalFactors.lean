import Su2Exchange.Incidence

/-! Uniform smallness of the full weighted replica row from the physical Pfaffian at fixed transformation range. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

variable {p : I → Site (n*3)} {J : ℕ} {D : ℝ}

variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

omit [DecidableEq I] in
theorem small_interaction (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ)
    (h : Extension β m V s f) (hP : SmallImage p J P u R δ z) (N : ℕ) :
    Controlled (fun e w => factor f z e (P w)) u R (expandedShell p J)
      (longShells n N) (uniformFactors n s (smallCoeff s δ N)) := by
  intro e w hw
  have hb : |layerLog f z e.1 e.2.val (P w)| ≤ uniformFactors n s (smallCoeff s δ N) e := by
    apply scale_split hs hδ N e (layer_global h hs hm hm' e z (P w))
    rcases hw with hlong|hlocal
    · exact Or.inr hlong
    exact Or.inl (layer_bound h hs hm hm' hδ e z (P w) fun l hl =>
      hP l w fun i hi => hlocal i (through_shell e J hl.le hi))
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hb).1,Real.exp_le_exp.mpr (abs_le.mp hb).2⟩

theorem factor_row (hs : 0 < s) (hδ : 0 ≤ δ)
    (hp : multiplicity (n:=n) p s D) (hD : 0 ≤ D) (J N : ℕ) (i : I) :
    Row (expandedShell p J) (fun e => 4 * uniformFactors n s (smallCoeff s δ N) e)
      (rho (n:=n) p) (2*(s/8)) i ≤
      4 * smallCoeff s δ N * rowCost s D J := by
  have he : (fun e => 4 * uniformFactors n s (smallCoeff s δ N) e) =
      uniformFactors n s (4 * smallCoeff s δ N) := by
    funext e
    rw [uniformFactors,uniformFactors,mul_assoc]
  rw [he]
  exact expanded_row hs hp hD _ _ (mul_nonneg (by norm_num) (smallCoeff_nonneg hs hδ N))

theorem rowCost_pos (hs : 0 < s) (hD : 0 < D) (J : ℕ) : 0 < rowCost s D J := by
  have hp := cost_pos (show 0 < s/4 by positivity)
  have hl : 0 < 1-Real.exp (-(s/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold rowCost
  positivity

theorem small_rows (hs : 0 < s) (hD : 0 < D) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ 4 * smallCoeff s δ N * rowCost s D J ≤ ε := by
  have hc := shellCost_pos s hs
  have hd := rowCost_pos hs hD J
  let δ := ε / (8 * shellCost s * rowCost s D J)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(s/2))).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨N,hN⟩ := (ht.eventually_lt_const (half_pos hδ)).exists
  rw [← Real.exp_nat_mul,mul_comm (N:ℝ)] at hN
  refine ⟨N,δ,hδ,?_⟩
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show δ + 2 * Real.exp (-(s/2) * (N:ℝ)) ≤ 2*δ by linarith) hc.le)
      (by norm_num : (0:ℝ) ≤ 4)) hd.le
  apply hx.trans_eq
  unfold δ
  field_simp
  ring

end XuGap.Su2Construction.Exchange
end
