import HeatDyadic

/-!
# The reflected estimate yields a unique weighted remainder and the same unweighted cuts
-/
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

variable {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b : ℕ}

omit [CompleteSpace H] in
theorem heat_unique (S : JointSpectrum H) {X Y : H →L[ℂ] H}
    (e : ∀ d : ℝ, 0 < d → S.cut d * X * S.cut d = S.cut d * Y * S.cut d) :
    X = Y := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have k (W : H →L[ℂ] H) :
      Tendsto (fun j : ℕ => ⟪S.cut j u,W (S.cut j v)⟫_ℂ) atTop (𝓝 ⟪u,W v⟫_ℂ) :=
    (S.cut_tendsto u).inner ((W.continuous.tendsto v).comp (S.cut_tendsto v))
  refine tendsto_nhds_unique (k X) ((k Y).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with j hj
  have d := congrArg (fun W : H →L[ℂ] H => ⟪u,W v⟫_ℂ)
    (e j (by exact_mod_cast hj))
  simpa only [ContinuousLinearMap.mul_apply,← (S.cut_band _).hermitian] using d.symm

def heatOperator (S : JointSpectrum H) (R : ℝ → ℝ → H →L[ℂ] H) (b : ℕ) (t : ℝ) :=
  limUnder atTop (heatSequence S R b t)

theorem heat_ope {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hb : heatBound S Ω R C p) (hd : δ < p) (hp : 0 < δ)
    (hx : heatGrowth R B N m) (gap : 4*(N+δ) < (b:ℝ)) :
    (∀ᶠ t in atTop, (∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ 2 * Real.exp (-δ*t) * K^(m+b)) ∧
      Tendsto (heatSequence S R (m+b) t) atTop (𝓝 (heatOperator S R (m+b) t)) ∧
      ‖heatOperator S R (m+b) t‖ ≤ (1+4*2^(m+b)) * (2*Real.exp (-δ*t)) ∧
      ∀ d : ℝ, 0 < d → S.cut d * heatOperator S R (m+b) t * S.cut d =
        heatDamp S (m+b+1) * R t d * heatDamp S (m+b+1)) ∧
    (∀ d : ℝ, 0 < d → Tendsto (fun t => R t d) atTop (𝓝 0)) := by
  have h := heat_power hc hm hs cp hb hd hx gap
  refine ⟨?_,fun _ d => heat_fixed_band hc hp h d⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ht'
  obtain ⟨Y,hy,hc',eq⟩ := heat_weighted hc ht' (by positivity) ht
  rw [heatOperator,hy.limUnder_eq]
  exact ⟨ht,hy,hc',eq⟩

#print axioms XuGap.EnergyUnits.heat_unique
#print axioms XuGap.EnergyUnits.heat_ope

end EnergyUnits
end XuGap
