import PressureRatio.Witness

/-! A period-dependent comparison. Its scale and sign tests use the same original ratio. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

structure Light (V u : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < u i
  small : ∀ i, u i ≤ 1
  fade : Tendsto (fun i => -Real.log (u i) / V i) atTop (𝓝 0)

def SignTest (X : Model) (u : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Ioo X.lo X.hi, ∀ c, StrictMono c →
    ∀ H r e, X.At x i c H r e → H ≤ B → -e ≤ ε * (1+u i*r)

structure Input (X : Model) (u : ℕ → ℝ) : Prop where
  raw : Frame X
  high : JointPoint X
  wt : Light X.V u
  sign : SignTest X u

theorem unweighted (g : Input X u) : Scaled X := by
  intro B ε hε
  filter_upwards [g.sign B ε hε] with i hi
  intro x hx c hc H r e h k
  exact (hi x hx c hc H r e h k).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_of_le_one_left h.pos.le (g.wt.small i)) _) hε.le)

theorem fixed_scaled (g : Input X u) (p : 0 < t) (b : t ≤ 1) : Scaled (fixed X t) := by
  intro B ε hε
  filter_upwards [unweighted g B (ε*t) (mul_pos hε p)] with i hi
  intro x hx c hc H r e h k
  have a := hi x hx c hc H (r/t) e (untilt g.raw (u := fun _ => t) p hx h) k
  rw [mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ p.ne'] at a
  exact a.trans (mul_le_mul_of_nonneg_left (add_le_add_right b _) hε.le)

theorem at_row (g : Input X u) (i : ℕ) : RealData (row X (u i)) :=
  auxiliary (fixed_frame g.raw g.high (g.wt.pos i) (g.wt.small i))
    (fixed_high g.raw g.high (g.wt.pos i)) (fixed_scaled g (g.wt.pos i) (g.wt.small i))

theorem log_bound (g : Input X u) : ∃ B : ℝ, ∀ i, -Real.log (u i) ≤ B * X.V i := by
  obtain ⟨B,h⟩ := g.wt.fade.bddAbove_range
  exact ⟨B,fun i => (div_le_iff₀ (zero_lt_one.trans_le (g.raw.volume_one i))).mp (h (mem_range_self i))⟩

end PressureRatio

#print axioms PressureRatio.unweighted
#print axioms PressureRatio.fixed_scaled
#print axioms PressureRatio.at_row
#print axioms PressureRatio.log_bound
