import VacuumShare.Example

/-! An active parameter gives strictly positive energy at every real coupling and every period. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

theorem row_log (t x : ℝ) :
    logDeriv (fun u : ℝ => Real.exp (1 + t*Real.exp (-u))) x = -(t*Real.exp (-x)) := by
  have h := ((((hasDerivAt_id' x).neg.exp).const_mul t).const_add 1).exp
  rw [logDeriv,Pi.div_apply,h.deriv]
  field_simp
  ring

theorem row_energy (t : ℝ) (i N : ℕ) (x : ℝ) :
    (exampleRow t).en i N x = 3 / (4 * Real.pi ^ 2) * (t*Real.exp (-x)) := by
  simp only [Model.en,exampleRow,Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,row_log]
  rw [neg_sub,sub_eq_add_neg,Real.exp_add]
  field_simp
  ring

theorem row_limit {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ} (w : (exampleRow t).At x i c H r e) :
    e = 3 / (4 * Real.pi ^ 2) * (t*Real.exp (-x)) :=
  tendsto_nhds_unique w.energy (tendsto_const_nhds.congr fun _ => (row_energy _ _ _ _).symm)

theorem example_sign {t : ℝ} (ht : 0 ≤ t) : Scaled (exampleRow t) := by
  intro K ε hε
  refine Eventually.of_forall fun i x _ c _ H r e h _ => ?_
  rw [row_limit h]
  have := h.pos
  exact (neg_nonpos_of_nonneg (by positivity)).trans (by positivity)

end VacuumShare

#print axioms VacuumShare.row_log
#print axioms VacuumShare.row_energy
#print axioms VacuumShare.row_limit
#print axioms VacuumShare.example_sign
