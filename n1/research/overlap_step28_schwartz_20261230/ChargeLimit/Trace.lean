import ChargeLimit.Positive
import ChargeLimit.Reference

/-! The one fixed real number needed for the charge construction.
It is the sum of two nonnegative real vacuum readings. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
open Paired Grid
variable {T : QuantumTheory} {z y : ℂ}

/-- Positivity is a consequence of the finite Gram matrices. No sign
hypothesis on an individual off-diagonal anticommutator is used. -/
theorem reading_nonneg (P : Paired T) (W : Kinematics T) : 0 ≤ reading P W := by
  obtain ⟨L,_,hr⟩ := patch_reading P W standard standard
  obtain ⟨m,hm,h₁⟩ := (hr.and (eventually_ge_atTop 11)).exists
  apply bulk_nonneg (fun c => P.Xv W (tr c (tile standard))) (L:=L)
    (norm_nonneg (P.Xv W (tile standard))) (fun c => (P.shift_norm W c _).le) 24
  · intro c e hce
    exact P.local_orthogonal W (r:=4) (by norm_num)
      (by norm_num at hce; linarith) (standard_support.move c) (standard_support.move e)
  · intro N c hc
    rw [← map_sum,← translated_patch standard N c,P.shift_inner W,hm N c hc]
    exact reference_plateau P W h₁

def trace (W : Kinematics T) (z y : ℂ) : ℝ :=
  ∑ α : Fin 2, reading (currents W z y α) W

theorem trace_nonneg (W : Kinematics T) (z y : ℂ) : 0 ≤ trace W z y :=
  Finset.sum_nonneg fun _ _ => reading_nonneg _ _

theorem trace_zero (W : Kinematics T) (z y : ℂ) :
    trace W z y = 0 ↔ ∀ α, reading (currents W z y α) W = 0 := by
  rw [trace,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => reading_nonneg _ _)]
  simp

/-- Main criterion. The continuum Wightman and conservation inputs
are exactly those of the target. The algebraic word-domain choice is
exhibited separately. The right hand side has no limit quantifier. -/
theorem charge_criterion (W : SectorBase T) (D : WordCore W) (c : conserved T z y) :
    (∃! pair : Charge T × Charge T, LimitPair (kinBase W) c pair.1 pair.2) ↔
      trace (kinBase W) z y = 0 :=
  (step28_iff W D c).trans (trace_zero _ _ _).symm

theorem obstruction (W : Kinematics T) (c : conserved T z y)
    (he : 0 < trace W z y) : ¬ ∃ Q S, LimitPair W c Q S := by
  rintro ⟨Q,S,ha⟩
  exact he.ne' ((trace_zero _ _ _).mpr (reading_of_limits W ha))

/-- A weak limit with one *fixed* standard clock already forces the
necessary scalar equalities when both vacuum limits vanish on D. -/
theorem fixed_vacuum_obstruction (W : Kinematics T) (z y : ℂ)
    (hw : ∀ (α : Fin 2) (b : T.domain),
      Tendsto (fun m => ⟪(b:T.H),((currents W z y α).left (standard m) (vacuum W):T.H)⟫_ℂ)
        atTop (nhds 0) ∧
      Tendsto (fun m => ⟪(b:T.H),((currents W z y α).right (standard m) (vacuum W):T.H)⟫_ℂ)
        atTop (nhds 0)) : trace W z y = 0 := by
  rw [trace_zero]
  intro α
  exact reading_vacuum W _ (fun b => (hw α b).1) (fun b => (hw α b).2)

end ChargeLimit.Physical.Cells
