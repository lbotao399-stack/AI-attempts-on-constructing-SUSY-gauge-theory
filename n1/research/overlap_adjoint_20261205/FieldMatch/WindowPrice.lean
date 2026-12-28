import WindowFit

/-! # Bound the subtraction from its vacuum column on one growing band -/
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

theorem window_price {a : ℝ} (loc : P.Local g q.positive hookTests)
    (hg : S.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (time : heatTime v S)
    (hm : heatMeasured S s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    [FiniteDimensional ℂ U] (hs : shortSpace P q U) (mem : ∀ t, shortRestrict (Y t) ∈ U)
    (hx : shortPrice X) (hc : heatCompatible S (X-Y))
    (ha : 0 < a) (hp : 0 < p) (h : windowVacuum (s.Ω:H) (X-Y) a p A) :
    shortPrice (X-Y) := by
  obtain ⟨C,N,n,hN,hg'⟩ := hx
  let w : ℝ → U := fun t => ⟨_,mem t⟩
  have hv (K : Ici (1:ℝ)) :
      Tendsto (fun t => (shortScale N t • w t).val K s.Ω) atTop (𝓝 0) := by
    have lim : Tendsto (fun t => shortScale N t • (X-Y) t K s.Ω) atTop (𝓝 0) :=
      short_scaled_limit (by linarith : -p < N+1) (window_fixed hg hc ha h K.val K.property)
    have u := (short_background (s.Ω:H) hg' K.val K.property).sub lim
    simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,smul_sub,sub_sub_cancel,sub_zero]
      using u
  have l := short_readings loc hg cut time hm hs _ hv
  have hy : shortPrice Y := by
    refine short_agree (short_basis hs hN w l) ?_
    intro t K hk
    change Y t (max 1 K) = Y t K
    rw [max_eq_right hk]
  refine short_agree (short_combine (X:=X) ⟨C,N,n,hN,hg'⟩ hy (-1)) ?_
  intro t K _
  simp only [neg_one_smul,Pi.sub_apply,sub_eq_add_neg]

#print axioms XuGap.EnergyUnits.window_price

end EnergyUnits
end XuGap
