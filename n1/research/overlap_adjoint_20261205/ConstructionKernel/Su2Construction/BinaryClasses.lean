import Su2Construction.SeamPeriod

/-! The six independent periods and their representatives. The count
refers to gauge classes of closed external probes, with no restriction
on their vacuum coefficient. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

theorem alternating_flip (p : Plane → ZMod 2) (μ ν : Fin 4) :
    alternatingPeriods p μ ν = -alternatingPeriods p ν μ := by
  rcases lt_trichotomy μ ν with h|h|h
  · simp [alternatingPeriods,h,not_lt_of_ge h.le]
  · subst ν; simp [alternatingPeriods]
  · simp [alternatingPeriods,h,not_lt_of_ge h.le]

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)

theorem period_flip (hb : closedBackground B) (x : Site n) (μ ν : Fin 4) :
    period B x μ ν = -period B x ν μ := by
  unfold period
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun t : Equiv.Perm (Site n) => t x)
    ((shift_commuting μ ν).pow_pow i j).eq
  simp only [Equiv.Perm.mul_apply] at h
  rw [h,hb.2.1]

theorem recover_period (hb : closedBackground B) :
    alternatingPeriods (sixPeriods B) = period B 0 := by
  funext μ ν
  rcases lt_trichotomy μ ν with h|h|h
  · simp [alternatingPeriods,h,sixPeriods]
  · subst ν; simp [alternatingPeriods,period,hb.1]
  rw [alternating_flip,period_flip B hb 0 μ ν]
  simp [alternatingPeriods,h,sixPeriods]

theorem six_iff (C : Site n → Fin 4 → Fin 4 → ZMod 2) (hb : closedBackground B)
    (hc : closedBackground C) :
    sixPeriods B = sixPeriods C ↔ ∃ η : Link n → ZMod 2, B + coboundary η = C := by
  rw [← same_flux B C hb hc]
  constructor
  · intro h
    rw [← recover_period B hb,← recover_period C hc,h]
  intro h
  funext i
  rw [sixPeriods,sixPeriods,h]

variable (p : Plane → ZMod 2)

theorem sheet_closed : closedBackground (sheet n (alternatingPeriods p)) := by
  let s := sheet n (alternatingPeriods p)
  have hd (x : Site n) (μ : Fin 4) : s x μ μ = 0 := by simp [s,sheet,alternatingPeriods]
  have hf (x : Site n) (μ ν : Fin 4) : s x μ ν = -s x ν μ := by
    simp only [s,sheet,and_comm (a := (coord x μ).val + 1 = n),alternating_flip p μ ν]
    split <;> simp
  have hi (x : Site n) (μ ν ρ : Fin 4) (h : μ ≠ ν) (k : μ ≠ ρ) :
      s (advance x μ) ν ρ = s x ν ρ := by
    simp only [s,sheet,advance_coord_other _ μ ν h,advance_coord_other _ μ ρ k]
  change closedBackground s
  refine ⟨hd,hf,?_⟩
  intro x μ ν ρ
  by_cases h : μ = ν
  · subst ν; simp [hd]
  by_cases k : μ = ρ
  · subst ρ; rw [hd,hd,hf _ ν μ,hf x ν μ]; abel
  by_cases l : ν = ρ
  · subst ρ; simp [hd]
  rw [hi x μ ν ρ h k,hi x ν μ ρ (Ne.symm h) l,hi x ρ μ ν (Ne.symm k) (Ne.symm l)]
  abel

theorem sheet_realizes : sixPeriods (sheet n (alternatingPeriods p)) = p := by
  let x : Site n := ((n-1:ℕ),(n-1:ℕ),(n-1:ℕ),(n-1:ℕ))
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx (μ : Fin 4) : (coord x μ).val + 1 = n := by
    fin_cases μ <;> simp [coord,x,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : n-1<n)] <;> omega
  have hs : onSeams (sheet n (alternatingPeriods p)) Finset.univ := by
    intro μ _ y ν hy
    simp [sheet,hy.ne]
  funext i
  rw [sixPeriods,← period_origin _ (sheet_closed p) x,
    seam_period _ (sheet_closed p) hs x _ _ (hx _) (hx _)]
  simp [sheet,hx,alternatingPeriods,i.property]

theorem plane_count : Fintype.card (Plane → ZMod 2) = 64 := by
  rw [Fintype.card_fun,ZMod.card,show Fintype.card Plane = 6 by decide]
  rfl

end XuGap.Su2Construction
end
