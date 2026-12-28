import FixedUpper
import ShortControl

/-! # The vacuum criterion requires no separate bound on the Wilson coefficients -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

open Compose Continuum
variable {D : Submodule ℂ H} {s : Sector D} {v : Motion s} {g : Generators v}
    {Λ : Type*} {P : PointFamily v Λ} {q : Charges g P.grade}
    {X Y : ℝ → ℝ → H →L[ℂ] H} {U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H)}

omit [CompleteSpace H] in
theorem fixed_scaled (hN : 0 ≤ N) (hx : heatGrowth X C N n)
    (h : fixedVacuum Ω (X - Y) b) (K : ℝ) (hk : 1 ≤ K) :
    Tendsto (fun t => shortScale N t • Y t K Ω) atTop (𝓝 0) := by
  have lim : Tendsto (fun t => shortScale N t • (X-Y) t K Ω) atTop (𝓝 0) := by
    apply short_scaled_limit (M := K^b) (R := 0) (by linarith)
    filter_upwards [h 1 zero_lt_one] with t ht
    simpa only [zero_mul,Real.exp_zero,mul_one,one_mul] using ht K hk
  have a := (short_background Ω hx K hk).sub lim
  simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,smul_sub,sub_sub_cancel,sub_zero] using a

theorem fixed_price (loc : P.Local g q.positive hookTests)
    (hg : S.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (time : heatTime v S)
    (hm : heatMeasured S s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    [FiniteDimensional ℂ U] (hs : shortSpace P q U) (mem : ∀ t, shortRestrict (Y t) ∈ U)
    (hx : shortPrice X) (h : fixedVacuum (s.Ω:H) (X-Y) b) :
    shortPrice (X-Y) := by
  obtain ⟨C,N,n,hN,hg'⟩ := hx
  let w : ℝ → U := fun t => ⟨_,mem t⟩
  have hv (K : Ici (1:ℝ)) :
      Tendsto (fun t => (shortScale N t • w t).val K s.Ω) atTop (𝓝 0) :=
    fixed_scaled hN hg' h K.val K.property
  have l := short_readings loc hg cut time hm hs _ hv
  have hy : shortPrice Y := by
    refine short_agree (short_basis hs hN w l) ?_
    intro t K hk
    change Y t (max 1 K) = Y t K
    rw [max_eq_right hk]
  refine short_agree (short_combine (X:=X) ⟨C,N,n,hN,hg'⟩ hy (-1)) ?_
  intro t K _
  simp only [neg_one_smul,Pi.sub_apply,sub_eq_add_neg]

theorem fixed_from_rate (hc : heatCompatible S R) (hp : 0 < δ)
    (h : heatControl S R δ b) : fixedControl S R b := by
  apply fixed_control hc
  intro ε he
  have l := (trace_exponential (neg_neg_of_pos hp)).const_mul 2
  rw [mul_zero] at l
  filter_upwards [h.1,l.eventually (gt_mem_nhds he)] with t ht hε
  intro K hK
  exact (ht.1 K hK).trans (mul_le_mul_of_nonneg_right hε.le (pow_nonneg (zero_le_one.trans hK) _))

#print axioms XuGap.EnergyUnits.fixed_scaled
#print axioms XuGap.EnergyUnits.fixed_price
#print axioms XuGap.EnergyUnits.fixed_from_rate

end EnergyUnits
end XuGap
