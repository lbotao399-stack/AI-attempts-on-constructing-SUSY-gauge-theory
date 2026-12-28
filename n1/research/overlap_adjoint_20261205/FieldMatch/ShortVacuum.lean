import ShortPrice

/-! # Vacuum separation for a point field by the shrinking-region estimate -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

variable {J : JointSpectrum H} {p : Bool}

theorem short_bound {V : ℝ → H →L[ℂ] H} (h : heatField P q p 0 V) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ‖V K‖ ≤ C * K^n := by
  obtain ⟨A,eq,_⟩ := h
  have hc := A.nonneg
  refine ⟨A.cost*2^A.order,A.order,by positivity,fun K hk => ?_⟩
  have kp := zero_lt_one.trans_le hk
  rw [eq K kp,mul_assoc,← mul_pow]
  exact (A.bound kp).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+K ≤ 2*K) _) hc)

theorem short_separating (loc : P.Local g q.positive hookTests)
    (hg : J.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → J.cut d = s.P d)
    (time : heatTime m J)
    (hm : heatMeasured J s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    {V : ℝ → H →L[ℂ] H} (h : heatField P q p 0 V)
    (hv : ∀ K : ℝ, 1 ≤ K → V K s.Ω = 0) :
    ∀ d : ℝ, 0 < d → V d = 0 := by
  let R : ℝ → ℝ → H →L[ℂ] H := fun _ => V
  have hR : ∀ t : ℝ, 0 ≤ t → heatField P q p (0 * Real.exp (-t)) (R t) :=
    fun t _ => by rw [zero_mul]; exact h
  have hc := heat_field_compatible cut hR
  have hs := heat_short_physical loc hg cut time hR
  obtain ⟨C,n,hC,hb⟩ := short_bound h
  have hx : heatGrowth R C 0 n := by
    refine ⟨hC,Eventually.of_forall fun t K hk => ?_⟩
    rw [zero_mul,Real.exp_zero,mul_one]
    exact hb K hk
  have hw : heatBound J s.Ω R 0 2 := by
    refine Eventually.of_forall fun t => ⟨0,by simp,fun K hk => ?_⟩
    simp only [R,hv K hk,map_zero]
  have small := heat_power (δ := 1) (b := 5) hc hm hs (by norm_num) hw (by norm_num) hx (by norm_num)
  intro d hd
  exact tendsto_nhds_unique tendsto_const_nhds (heat_fixed_band hc zero_lt_one small hd)

#print axioms XuGap.EnergyUnits.short_bound
#print axioms XuGap.EnergyUnits.short_separating

end EnergyUnits
end XuGap
