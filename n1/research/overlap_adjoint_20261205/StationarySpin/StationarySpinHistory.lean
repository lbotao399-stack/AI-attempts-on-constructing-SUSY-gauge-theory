import StationarySpinOrder
import XuGap.HaarSupport

/-!
# One primary history with all incoming stationary graphs in their physical order
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open Filter Topology MeasureTheory
variable {σ : HistoryScale} {t : Blocking} {l n N : ℕ} {α ε M : ℝ}
attribute [local instance] cellSide_ne regularHaar_finite regular_compact

theorem primary_history (σ : HistoryScale) (hL : σ.L = oddSide l) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε*(oddSide l:ℝ)^56 ≤ τ →
    let M := σ.provider.ceiling
    let G := projectedChange (M*ε)
    Tendsto (fun m : ℕ => comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G)) atTop (𝓝 0) ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ [NeZero m],
    ∀ (t : PrimaryHistory), t.applies σ → t.side t.depth = m →
    ∀ (p : RowSchedule m (oddSide l) t.depth), followsHistory (t.build σ.L) p →
    ∀ (z : Fin t.depth → ℂ), (∀ j, ‖z j-1‖ ≤ rowCap M ε) →
    ∀ (ap aq : Fin 4 → Bool) (μ : Measure (regularFields m (oddSide l) t.depth ε))
      (g : regularFields m (oddSide l) t.depth ε → ℝ),
    Integrable g μ → 0 ≤ g → 0 < (∫ t, g t ∂μ) →
    let X := rowDensity p (physicalHalf l) z ap g
    let Y := rowDensity p (physicalHalf l) z aq g
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G) := by
  have hl : 1 < oddSide l := by rw [←hL]; exact lt_trans (by decide) σ.hL
  obtain ⟨b,τ,hb,ht,c⟩ := row_threshold σ.provider.ha (provider_nonneg σ)
  refine ⟨b,τ,hb,ht,?_⟩
  intro ε he hs M G
  have w := c _ _ he hs
  obtain ⟨N,v⟩ := period_threshold σ.provider.ha he
  refine ⟨comparison_limit hb hl w.change_nonneg inverseConstant,N,?_⟩
  intro m hm _ t h hside p hq z hz ap aq μ g hw hg hpos
  exact w.densities (hq.paid (t.bound h)) (v m hm) hz hl (physicalHalf l) ap aq hw hg hpos

theorem primary_Haar_history (σ : HistoryScale) (hL : σ.L = oddSide l) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε*(oddSide l:ℝ)^56 ≤ τ →
    let M := σ.provider.ceiling
    let G := projectedChange (M*ε)
    Tendsto (fun m : ℕ => comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G)) atTop (𝓝 0) ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ [NeZero m],
    ∀ (t : PrimaryHistory) (h : t.applies σ) (e : t.side t.depth = m),
    let p := historySchedule (t.bound h) hL e
    ∀ (z : Fin t.depth → ℂ), (∀ j, ‖z j-1‖ ≤ rowCap M ε) →
    ∀ ap aq : Fin 4 → Bool,
    let μ := regularHaar m (oddSide l) t.depth ε
    let g : regularFields m (oddSide l) t.depth ε → ℝ := fun _ => 1
    let X := rowDensity p (physicalHalf l) z ap g
    let Y := rowDensity p (physicalHalf l) z aq g
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G) := by
  obtain ⟨b,τ,hb,ht,c⟩ := primary_history σ hL
  refine ⟨b,τ,hb,ht,?_⟩
  intro ε he hs M G
  obtain ⟨hlim,N,d⟩ := c _ he hs
  refine ⟨hlim,N,?_⟩
  intro m hm _ t h e p z hz ap aq
  obtain ⟨hu,hp⟩ := regularHaar_constant m (oddSide l) t.depth he
  exact d m hm t h e p (historySchedule_follows (t.bound h) hL e)
    z hz ap aq _ _ hu (fun _ => zero_le_one) hp

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.primary_history
#print axioms XuGap.MagneticGrid.SignedCell.primary_Haar_history

/-!
# The original fine Wilson and collar factor on the whole regular history
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
variable {α ε M : ℝ} {N l : ℕ} [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}
open XuGap.ActualFiniteSU2OverlapU01 (gaugeDensity)
open XuGap.ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
open XuGap.OriginalMeasure (density_at_one density_nonneg)
attribute [local instance] fieldHaar_probability fieldHaar_open

theorem regular_integral_positive (he : 0 < ε) {g : commonFields m L N → ℝ}
    (hc : Continuous g) (hg : 0 ≤ g) (ho : 0 < g 1) :
    0 < (∫ U : regularFields m L N ε, g U.val ∂regularHaar m L N ε) := by
  have h := regular_integrable (m:=m) (L:=L) (N:=N) (δ:=ε) (hc.comp continuous_subtype_val)
  apply (integral_pos_iff_support_of_nonneg (fun U : regularFields m L N ε => hg U.val) h).mpr
  rw [regularHaar,comap_subtype_coe_apply (regularFields_closed _ _ _ _).measurableSet]
  refine Measure.measure_pos_of_mem_nhds (fieldHaar m L N) (x:=(1:commonFields m L N)) ?_
  have h1 := regularFields_one m L N he
  have h2 : ∀ᶠ U in 𝓝 (1:commonFields m L N), 0 < g U := hc.continuousAt.eventually (lt_mem_nhds ho)
  exact Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun U hU => ⟨⟨U,hU.1⟩,hU.2.ne',rfl⟩)

def bareHistory (β : ℝ) (g : commonFields m L N → ℝ) (U : commonFields m L N) :=
  gaugeDensity β (U (Fin.last N)) * g U

theorem bareHistory_continuous (β : ℝ) {g : commonFields m L N → ℝ} (hg : Continuous g) :
    Continuous (bareHistory β g) :=
  ((gaugeDensity_continuous β).comp (continuous_apply (π:=fun i : Fin (N+1) =>
    Config (cellSide m L i.val)) (Fin.last N))).mul hg

theorem bareHistory_nonneg (β : ℝ) {g : commonFields m L N → ℝ} (hg : 0 ≤ g) :
    0 ≤ bareHistory β g := fun U => mul_nonneg (XuGap.OriginalMeasure.density_nonneg β _) (hg U)

theorem bareHistory_one (β : ℝ) {g : commonFields m L N → ℝ} (hg : 0 < g 1) :
    0 < bareHistory β g 1 := mul_pos (density_at_one (cellSide m L (Fin.last N).val) β) hg

theorem bareHistory_integral (β : ℝ) (he : 0 < ε) {g : commonFields m L N → ℝ}
    (hc : Continuous g) (hg : 0 ≤ g) (ho : 0 < g 1) :
    let μ := regularHaar m L N ε
    let d : regularFields m L N ε → ℝ := fun U => bareHistory β g U.val
    Integrable d μ ∧ 0 ≤ d ∧ 0 < ∫ U, d U ∂μ :=
  ⟨regular_integrable ((bareHistory_continuous β hc).comp continuous_subtype_val),
    fun U => bareHistory_nonneg β hg U.val,
    regular_integral_positive he (bareHistory_continuous β hc) (bareHistory_nonneg β hg)
      (bareHistory_one β ho)⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.regular_integral_positive
#print axioms XuGap.MagneticGrid.SignedCell.bareHistory
#print axioms XuGap.MagneticGrid.SignedCell.bareHistory_continuous
#print axioms XuGap.MagneticGrid.SignedCell.bareHistory_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.bareHistory_one
#print axioms XuGap.MagneticGrid.SignedCell.bareHistory_integral

/-!
# Common periodic gauge configurations with the original SU(2) collar
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
variable {α ε M : ℝ} {N l : ℕ} [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne regularHaar_finite regular_compact
variable {k : Fin N → ℕ} {z : Fin N → ℂ} {ap aq : Fin 4 → Bool}
open XuGap.ActualFiniteSU2OverlapU01 (gaugeDensity)
open XuGap.ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
open XuGap.OriginalMeasure (density_at_one density_nonneg)
attribute [local instance] fieldHaar_probability fieldHaar_open

theorem primary_bare_history (σ : HistoryScale) (hL : σ.L = oddSide l) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε*(oddSide l:ℝ)^56 ≤ τ →
    let M := σ.provider.ceiling
    let G := projectedChange (M*ε)
    Tendsto (fun m : ℕ => comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G)) atTop (𝓝 0) ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ [NeZero m],
    ∀ (t : PrimaryHistory), t.applies σ → t.side t.depth = m →
    ∀ (p : RowSchedule m (oddSide l) t.depth), followsHistory (t.build σ.L) p →
    ∀ (z : Fin t.depth → ℂ), (∀ j, ‖z j-1‖ ≤ rowCap M ε) →
    ∀ (ap aq : Fin 4 → Bool) (β : ℝ) (g : commonFields m (oddSide l) t.depth → ℝ),
    Continuous g → 0 ≤ g → 0 < g 1 →
    let μ := regularHaar m (oddSide l) t.depth ε
    let d : regularFields m (oddSide l) t.depth ε → ℝ := fun U => bareHistory β g U.val
    let X := rowDensity p (physicalHalf l) z ap d
    let Y := rowDensity p (physicalHalf l) z aq d
    let P := ∫ t, X t ∂μ
    let Q := ∫ t, Y t ∂μ
    Integrable X μ ∧ Integrable Y μ ∧ 0 < P ∧ 0 < Q ∧
    (∫ t, |X t/P-Y t/Q| ∂μ) ≤ comparisonCost
      (∑' j : ℕ, pressureChange (oddSide l) (m*(oddSide l)^j) b inverseConstant G) := by
  obtain ⟨b,τ,hb,ht,c⟩ := primary_history σ hL
  refine ⟨b,τ,hb,ht,?_⟩
  intro ε he hs M G
  obtain ⟨hlim,N,d⟩ := c _ he hs
  refine ⟨hlim,N,?_⟩
  intro m hm _ t h e p hp z hz ap aq β g hc hg ho
  obtain ⟨hu,hn,hq⟩ := bareHistory_integral β he hc hg ho
  exact d m hm t h e p hp z hz ap aq _ _ hu hn hq

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.primary_bare_history
