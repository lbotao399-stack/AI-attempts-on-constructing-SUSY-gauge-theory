import OrbitVacuum

/-! # The marked vector at every observing level, with the physical denominator -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable (P : Grasp Y B δ) (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))
    (clip : RG.Clip) (β : ℝ) (q : RG.BudgetPoint) (k : ℕ)

def downMark (i : ℕ) (O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)) :=
  descend a step i k (orbitMark P clip β O q.threshold)

theorem downMark_top (O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)) :
    downMark P a step clip β q k k O = orbitMark P clip β O q.threshold :=
  descend_self a step _ _

theorem downMark_empty (u : Orbit (mid (a k) B)) :
    downMark P a step clip β q k k (fun _ => 1) u =
      bareVector P clip β q.threshold u.1 := by
  rw [downMark_top,orbitMark_one]

theorem downMark_step {i : ℕ} (h : i < k)
    (O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)) :
    downMark P a step clip β q k i O = step i (downMark P a step clip β q k (i+1) O) :=
  descend_recurrence a step h _

variable {A : Orbit (mid (a k) B) → Pane (mid (a k) B)}
    (hr : Roof (mid (a k) B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
    (hs : P.roundZ ≤ (mid (a k) B).val)
    (hf : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitValue (step i W) = orbitValue W)
    (hb : ∀ O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B),
      Tame O → RG.Envelope (orbitMark P clip β O q.threshold))
    {i : ℕ} (hi : i ≤ k)
include hr ht hu he hs hf hb hi

theorem downMark_value {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)} (ho : Tame O) :
    RG.Envelope (downMark P a step clip β q k i O) ∧
    orbitValue (downMark P a step clip β q k i O) =
      latticeIntegral 0 (actionCutoff q.threshold β (flowAction clip)) O /
        massIntegral (mid (a k) B) := by
  have h := descend_reading a step hi hf _ (hb O ho)
  exact ⟨h.1,h.2.trans (roof_integral P clip β hr ht hu he hs ho).2⟩

theorem downMark_vacuum :
    orbitValue (downMark P a step clip β q k i (fun _ => 1)) ≠ 0 := by
  have h : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  rw [(downMark_value P a step clip β q k hr ht hu he hs hf hb hi (tame_const 1)).2]
  exact div_ne_zero (action_finite (b:=β) (flowAction_smooth clip) q.threshold_pos h
    (tame_const 1)).2 mass_ne

theorem downMark_expectation {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)}
    (ho : Tame O) :
    orbitValue (downMark P a step clip β q k i O) /
      orbitValue (downMark P a step clip β q k i (fun _ => 1)) =
      expectation 0 (actionCutoff q.threshold β (flowAction clip)) O := by
  rw [(downMark_value P a step clip β q k hr ht hu he hs hf hb hi ho).2,
    (downMark_value P a step clip β q k hr ht hu he hs hf hb hi (tame_const 1)).2,
    div_div_div_cancel_right₀ mass_ne]
  rfl

theorem downMark_correlation (s : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {n : ℕ}
    (l : Fin n → Paper.Field) (f : (Fin n → Space) → ℂ) :
    (∑ x : Fin n → Paper.Lattice (mid (a k) B),
      (s:ℂ)^(4*n) * f (fun i => position s (x i)) *
      (orbitValue (downMark P a step clip β q k i (ConnectedCutoff.column x l Z)) /
       orbitValue (downMark P a step clip β q k i (fun _ => 1)))) =
    latticeCorrelation (N:=mid (a k) B) s 0
      (actionCutoff q.threshold β (flowAction clip)) Z l f := by
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [downMark_expectation P a step clip β q k hr ht hu he hs hf hb hi (column_tame x l Z)]
  rfl

end
end Paper.Occupied
