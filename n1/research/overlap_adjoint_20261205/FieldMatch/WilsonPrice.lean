import WilsonLocal
import ShortControl

/-!
# Growth bounds for every radius up to one
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open UniformGradient
variable {w : Momentum} {z : Z} {v : ℂ} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z w}

variable {X Y : ℝ → ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem wilson_combine (hx : wilsonGrowth X) (hy : wilsonGrowth Y) (c : ℂ) :
    wilsonGrowth (fun t K => X t K + c • Y t K) := by
  obtain ⟨A,N,n,hA,hN,h⟩ := hx
  obtain ⟨B,M,j,hB,hM,k⟩ := hy
  refine ⟨A+‖c‖*B,max N M,max n j,by positivity,le_max_of_le_left hN,fun t ht K hk => ?_⟩
  have enlarge (C R : ℝ) (i : ℕ) (hc : 0 ≤ C) (hr : R ≤ max N M) (hi : i ≤ max n j) :
      C * Real.exp (R*t) * K^i ≤ C * Real.exp (max N M*t) * K^(max n j) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)) hc)
      (pow_le_pow_right₀ hk hi) (pow_nonneg (zero_le_one.trans hk) _) (by positivity)
  have a := (h t ht K hk).trans (enlarge _ _ _ hA (le_max_left _ _) (le_max_left _ _))
  have b := (k t ht K hk).trans (enlarge _ _ _ hB (le_max_right _ _) (le_max_right _ _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul c (Y t K)]
  exact (add_le_add a (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_eq (by ring)

omit [CompleteSpace H] in
theorem wilson_bound (hx : wilsonGrowth X)
    (h : ∀ t, 0 ≤ t → ∀ K, 1 ≤ K → ‖Y t K‖ ≤ ‖X t K‖) : wilsonGrowth Y := by
  obtain ⟨C,N,n,hC,hN,k⟩ := hx
  exact ⟨C,N,n,hC,hN,fun t ht K hk => (h t ht K hk).trans (k t ht K hk)⟩

theorem wilson_point (A : Point s)
    (h : ∀ t K : ℝ, 1 ≤ K → ‖X t K‖ ≤ ‖A.block K‖) : wilsonGrowth X := by
  have hA := A.nonneg
  refine ⟨A.cost*2^A.order,0,A.order,by positivity,le_rfl,fun t _ K hk => ?_⟩
  have k := zero_lt_one.trans_le hk
  rw [zero_mul,Real.exp_zero,mul_one,mul_assoc,← mul_pow]
  exact (h t K hk).trans ((A.bound k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+K ≤ 2*K) _) hA))

theorem wilson_ordered (loc : P.Local g q.positive hookTests) (hw : w 0 = 0)
    (hu : ‖w‖ = 1) (a b : Λ) (h : ∀ t : ℝ, ∀ K : ℝ, 1 ≤ K →
      Tendsto (fun j => cutAt s K (orderedWord g q.positive P a b w (Real.exp (-t)) j))
        atTop (𝓝 (X t K))) : wilsonGrowth X := by
  obtain ⟨n,C,hC,bound⟩ := short_growth (q := q) loc hw hu a b
  let M := (P.point a).order + (P.point b).order
  refine ⟨C*2^n,(M:ℝ),n,by positivity,by positivity,fun t ht K hk => ?_⟩
  have hr : Real.exp (-t) ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩
  apply le_of_tendsto (h t K hk).norm
  filter_upwards [bound _ hr] with j hj
  refine (short_unscale hr hk hj).trans_eq ?_
  change C * 2^n / Real.exp (-t)^M * K^n = _
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,div_inv_eq_mul]

#print axioms XuGap.EnergyUnits.wilson_combine
#print axioms XuGap.EnergyUnits.wilson_bound
#print axioms XuGap.EnergyUnits.wilson_point
#print axioms XuGap.EnergyUnits.wilson_ordered

end EnergyUnits
end XuGap
