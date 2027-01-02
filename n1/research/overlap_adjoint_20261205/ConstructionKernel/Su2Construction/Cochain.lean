import Su2Construction.CenterData

/-! The lattice two-form is alternating and closed with the signed cellular
coboundary. Its six periods are independent of the choice of lift. -/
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

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)
  (η : Link n → ZMod 2)

theorem exact_closed : closedBackground (coboundary η) := by
  unfold closedBackground coboundary
  refine ⟨fun x μ => ?_,fun x μ ν => ?_,fun x μ ν ρ => ?_⟩
  · abel
  · abel
  · rw [advance_comm x μ ν,advance_comm x μ ρ,advance_comm x ν ρ]
    abel

theorem shift_closed (hb : closedBackground B) : closedBackground (B + coboundary η) := by
  obtain ⟨h₁,h₂,h₃⟩ := hb
  obtain ⟨e₁,e₂,e₃⟩ := exact_closed η
  refine ⟨?_,?_,?_⟩
  · intro x μ
    simp only [Pi.add_apply,h₁,e₁,add_zero]
  · intro x μ ν
    simp only [Pi.add_apply,h₂ x μ ν,e₂ x μ ν,neg_add]
  · intro x μ ν ρ
    simp only [Pi.add_apply]
    convert congrArg₂ (· + ·) (h₃ x μ ν ρ) (e₃ x μ ν ρ) using 1
    abel

theorem shift_commuting (μ ν : Fin 4) :
    Commute (advancePerm (n := n) μ) (advancePerm ν) :=
  Equiv.Perm.ext fun x => advance_comm x ν μ

theorem orbit_sum (f : Site n → ZMod 2) (x : Site n) (μ : Fin 4) :
    (∑ i ∈ Finset.range n, (f (advance (((advancePerm μ)^i) x) μ) -
      f (((advancePerm μ)^i) x))) = 0 := by
  have h := Finset.sum_range_sub (fun j => f (((advancePerm μ)^j) x)) n
  rw [advancePow_n,pow_zero,sub_self] at h
  simpa only [pow_succ',Equiv.Perm.mul_apply] using h

theorem orbit_commute (x : Site n) (μ ν : Fin 4) (i : ℕ) :
    ((advancePerm μ)^i) (advance x ν) = advance (((advancePerm μ)^i) x) ν := by
  exact congrArg (fun p : Equiv.Perm (Site n) => p x) ((shift_commuting μ ν).pow_left i).eq

theorem plane_difference (f g : Site n → ZMod 2) (x : Site n) (μ ν : Fin 4) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      let z := ((advancePerm μ)^i) (((advancePerm ν)^j) x)
      (f (advance z μ) - f z) - (g (advance z ν) - g z)) = 0 := by
  simp only
  simp_rw [Finset.sum_sub_distrib (f := fun j =>
    f (advance (((advancePerm μ)^_) (((advancePerm ν)^j) x)) μ) -
      f (((advancePerm μ)^_) (((advancePerm ν)^j) x)))]
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  trans (0 : ZMod 2)
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => orbit_sum f _ μ
  · symm
    apply Finset.sum_eq_zero
    intro i _
    have h := orbit_sum (fun z => g (((advancePerm μ)^i) z)) x ν
    simp only [orbit_commute] at h
    exact h

theorem exact_period (x : Site n) (μ ν : Fin 4) : period (coboundary η) x μ ν = 0 := by
  have he (z : Site n) : coboundary η z μ ν =
      (η (advance z μ,ν) - η (z,ν)) - (η (advance z ν,μ) - η (z,μ)) := by
    unfold coboundary
    abel
  simp only [period,he]
  exact plane_difference (fun y => η (y,ν)) (fun y => η (y,μ)) x μ ν

theorem shift_period (x : Site n) (μ ν : Fin 4) :
    period (B + coboundary η) x μ ν = period B x μ ν := by
  have h : period (B + coboundary η) x μ ν = period B x μ ν + period (coboundary η) x μ ν := by
    simp only [period,Pi.add_apply,Finset.sum_add_distrib]
  rw [h,exact_period,add_zero]

theorem shift_parity (x : Site n) :
    fluxParity (B + coboundary η) x = fluxParity B x := by
  simp only [fluxParity,shift_period]

theorem period_advance (hb : closedBackground B) (x : Site n) (μ ν ρ : Fin 4) :
    period B (advance x ρ) μ ν = period B x μ ν := by
  have he (z : Site n) : B (advance z ρ) μ ν - B z μ ν =
      (B (advance z μ) ρ ν - B z ρ ν) - (B (advance z ν) ρ μ - B z ρ μ) := by
    have h := hb.2.2 z ρ μ ν
    exact sub_eq_zero.mp (by convert h using 1; abel)
  apply sub_eq_zero.mp
  unfold period
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,orbit_commute,he]
  exact plane_difference (fun z => B z ρ ν) (fun z => B z ρ μ) x μ ν

theorem period_pow (hb : closedBackground B) (x : Site n) (μ ν ρ : Fin 4) (k : ℕ) :
    period B (((advancePerm ρ)^k) x) μ ν = period B x μ ν := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (period_advance B hb _ μ ν ρ).trans ih

theorem period_origin (hb : closedBackground B) (x : Site n) (μ ν : Fin 4) :
    period B x μ ν = period B 0 μ ν := by
  have walk : ((advancePerm 0)^x.1.val)
      (((advancePerm 1)^x.2.1.val) (((advancePerm 2)^x.2.2.1.val)
        (((advancePerm 3)^x.2.2.2.val) (0:Site n)))) = x := by
    simp [advancePow,advanceN]
  conv => lhs; rw [← walk]
  simp only [period_pow B hb]

theorem parity_origin (hb : closedBackground B) (x : Site n) :
    fluxParity B x = fluxParity B 0 := by
  simp only [fluxParity,period_origin B hb x]

end XuGap.Su2Construction
end
