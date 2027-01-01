import TargetStressTransfer.Deviation

/-! Use the single measured smooth low transfer and the true four momentum commutators. One increment already gives the resolution used by the iteration. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {ι : Type*}
def gradient (T : ι → ℝ → Op) (i : ι × Fin 4) (E : ℝ) : Op :=
  changeBy (momentum U E i.2) (T i.1 E)

def LowReading (T : ι → ℝ → Op) (f : GoT.Test) (a e : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ t, (p : 0 < t) → t ≤ E → ∀ i,
    ‖average U (T i E) (unitAt f (inv_pos.mpr p))‖ ≤
      a * (E^3 * Real.sqrt E * t * Real.sqrt t)

omit [CompleteSpace H] in
theorem one_increment {S A : Op} {c b : ℝ} (r : 0 ≤ b) (l : ‖S‖ ≤ c) (h : ‖S-A‖ ≤ b) :
    ∃ Y : ℕ → Op, Weak atTop Y A ∧ ‖Y 0‖ ≤ c ∧
      ∀ j, ‖Y (j+1)-Y j‖ ≤ b / 2^j := by
  let Y : ℕ → Op := fun j => if j = 0 then S else A
  refine ⟨Y,?_,l,?_⟩
  · intro v w
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with i hi
      simp [Y,hi.ne'])
  intro j
  cases j with
  | zero =>
    simp only [Y, if_true, if_false, Nat.one_ne_zero, pow_zero,div_one, zero_add]
    exact (norm_sub_rev A S).le.trans h
  | succ j => simp [Y,div_nonneg r (by positivity : (0:ℝ) ≤ 2^(j+1))]

variable [Fintype ι] [Nonempty ι]

theorem resolve (sp : U.SpectrumIn forwardCone)
    {T : ι → ℝ → Op} (h : ∀ i, Compress (band U) (T i))
    {f : GoT.Test} (m : mass f = 1) {a e : ℝ} (u : LowReading U T f a e) :
    Resolution T (height (gradient U T)) a (4 * moment f) e := by
  intro E p q t r s i
  have g := height_nonneg (gradient U T) E
  have d := displacement U sp (F := E) (A := T i E) (h i E E p le_rfl) g
    (fun μ => le_height (gradient U T) (i,μ) E) m (inv_pos.mpr r)
  have d' := d.trans_eq (show t⁻¹ * (4 * moment f * height (gradient U T) E) =
      4 * moment f * height (gradient U T) E / t by ring)
  obtain ⟨Y,w,b,o⟩ := one_increment ((norm_nonneg _).trans d') (u E p q t r s i) d'
  exact ⟨Y,w,b, fun j => (o j).trans_eq (by ring)⟩

end
end TargetStressTransfer

#print axioms TargetStressTransfer.gradient
#print axioms TargetStressTransfer.LowReading
#print axioms TargetStressTransfer.one_increment
#print axioms TargetStressTransfer.resolve
