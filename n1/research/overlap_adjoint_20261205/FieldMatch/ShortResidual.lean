import ShortBasis

/-! # A crude growth bound for the difference with arbitrary local coefficients -/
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

variable {J : JointSpectrum H} {X Y : ℝ → ℝ → H →L[ℂ] H}
    {U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H)} {C N A p : ℝ} {n : ℕ}

omit [CompleteSpace H] in
theorem short_agree (h : shortPrice X) (e : ∀ t K, 1 ≤ K → X t K = Y t K) :
    shortPrice Y := by
  obtain ⟨B,R,m,hR,hB,k⟩ := h
  refine ⟨B,R,m,hR,hB,?_⟩
  filter_upwards [k] with t ht
  intro K hk
  rw [← e t K hk]
  exact ht K hk

theorem short_subtraction (loc : P.Local g q.positive hookTests)
    (hg : J.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → J.cut d = s.P d)
    (time : heatTime m J)
    (hm : heatMeasured J s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    [FiniteDimensional ℂ U] (hs : shortSpace P q U) (mem : ∀ t, shortRestrict (Y t) ∈ U)
    (hN : 0 ≤ N) (hp : 0 < p) (ha : 0 ≤ A)
    (hx : heatGrowth X C N n) (hc : heatCompatible J (X - Y))
    (h : heatBound J s.Ω (X - Y) A p) :
    shortPrice Y := by
  let v : ℝ → U := fun t => ⟨_,mem t⟩
  have hv (K : Ici (1:ℝ)) :
      Tendsto (fun t => (shortScale N t • v t).val K s.Ω) atTop (𝓝 0) :=
    short_vacuum_growth hN hp ha hg hx hc h K.val K.property
  have l := short_readings loc hg cut time hm hs _ hv
  apply short_agree (short_basis hs hN v l)
  intro t K hk
  change Y t (max 1 K) = Y t K
  rw [max_eq_right hk]

theorem short_difference (loc : P.Local g q.positive hookTests)
    (hg : J.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → J.cut d = s.P d)
    (time : heatTime m J)
    (hm : heatMeasured J s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    [FiniteDimensional ℂ U] (hs : shortSpace P q U) (mem : ∀ t, shortRestrict (Y t) ∈ U)
    (hp : 0 < p) (ha : 0 ≤ A) (hx : shortPrice X)
    (hc : heatCompatible J (X - Y)) (h : heatBound J s.Ω (X - Y) A p) :
    shortPrice (X - Y) := by
  obtain ⟨B,R,k,hR,hB⟩ := hx
  have hy := short_subtraction loc hg cut time hm hs mem hR hp ha hB hc h
  refine short_agree (short_combine (X:=X) ⟨B,R,k,hR,hB⟩ hy (-1)) ?_
  intro t K _
  simp only [neg_one_smul,Pi.sub_apply,sub_eq_add_neg]

#print axioms XuGap.EnergyUnits.short_agree
#print axioms XuGap.EnergyUnits.short_subtraction
#print axioms XuGap.EnergyUnits.short_difference

end EnergyUnits
end XuGap
