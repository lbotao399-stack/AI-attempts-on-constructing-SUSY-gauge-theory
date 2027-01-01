import Step05ActualNativeRfineWeighted432
import Step05ActualNativeRectangularWeightedAdd432
import Step05ReboundOriginalL0Core432

/-! Exact original shifted gauge Gram G0, on the same literal
centered parent metric. Its full row/column cap is uniform before
the coarse period and uses the actual Rfine incidence. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance g0WeightN:NeZero N.val:=⟨N.ne_zero⟩
local instance g0WeightM:NeZero M.val:=⟨M.ne_zero⟩
local instance g0WeightMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "K" => RawTopOriginalGaugeSite432 N

theorem rawTopNativeG0WeightedRowsCols432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(ρ:ℝ)(hρ:0≤ρ):
    let a:=rawTopNativeFineGaugeAnchor432 N M step.L
    let B:=144*(Real.exp ρ)^2+((step.L:ℝ)⁻¹)^2
    (∀q:K,∑r:K,rawTopNativeRectWeight432 a a ρ (rawTopOriginalG0432 N step) q r≤B) ∧
    (∀r:K,∑q:K,rawTopNativeRectWeight432 a a ρ (rawTopOriginalG0432 N step) q r≤B):=by
  classical
  intro a B
  let b:=rawTopNativeFineSlotAnchor432 N M step.L
  let R:=rawTopOriginalRfine432 N
  let α:=((step.L:ℝ)⁻¹)^2
  have hα:0≤α:=sq_nonneg _
  obtain ⟨hRr,hRc⟩:=rawTopNativeRfineWeightedRowsCols432 N M step.L hNM ρ hρ
  -- Sharper rectangular product: use true row 6 and column 24 separately,
  -- and symmetry turns the resulting one-sided product price into both caps.
  have hTr:∀q:K,∑e:RawTopOriginalFineSlot432 N,rawTopNativeRectWeight432 a b ρ Rᵀ q e≤24*Real.exp ρ:=by
    intro q
    simp_rw [rawTopNativeRectWeightTranspose432]
    exact hRc q
  have hRR:=rawTopNativeRectWeightRowsProduct432 a b a ρ hρ Rᵀ R (24*Real.exp ρ) (6*Real.exp ρ)
    (by positivity) (by positivity) hTr hRr
  have hRR' :∀i:K,∑j:K,rawTopNativeRectWeight432 a a ρ (Rᵀ*R) i j≤144*(Real.exp ρ)^2:=by
    intro i
    exact (hRR i).trans_eq (by ring)
  have hsym:(Rᵀ*R)ᵀ=Rᵀ*R:=by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hRC:rawTopNativeRectCap432 a a ρ (Rᵀ*R) (144*(Real.exp ρ)^2):=by
    refine ⟨by positivity,hRR',?_⟩
    intro j
    have he:(∑i:K,rawTopNativeRectWeight432 a a ρ (Rᵀ*R) j i)=
        ∑i:K,rawTopNativeRectWeight432 a a ρ (Rᵀ*R) i j:=by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _=rawTopNativeRectWeight432 a a ρ (Rᵀ*R)ᵀ i j:=(rawTopNativeRectWeightTranspose432 a a ρ (Rᵀ*R) j i).symm
        _=_:=by rw [hsym]
    rw [←he]
    exact hRR' j
  have hI:=rawTopNativeRectCapSMul432 a a ρ α (1:Matrix K K ℝ) 1 (rawTopNativeRectCapOne432 a ρ)
  rw [abs_of_nonneg hα,mul_one] at hI
  have hG:=rawTopNativeRectCapAdd432 a a ρ (Rᵀ*R) (α•(1:Matrix K K ℝ))
    (144*(Real.exp ρ)^2) α hRC hI
  exact ⟨hG.2.1,hG.2.2⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0WeightedRowsCols432
