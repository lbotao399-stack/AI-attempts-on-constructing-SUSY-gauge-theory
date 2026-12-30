import ActualFineCoverCharge

/-! Extract one genuinely paid exponential spare from occurrences
with complete fine support. The array supplier is explicit: neither a
product of conditional expectations nor a new unproved physical
coefficient definition. -/
namespace Step17Source.Occupied.ConnectedTop
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open Step17Source.Occupied.NativePair Step17Source.Bilinear

/-- Actual paid path consequence of a complete joined forest occurrence.
Its cover is the SAME full determining support cover priced in the
weight below. Does not assert that the physical altered-law solver has
already produced such occurrences. -/
structure FineConnectedPath (N : ℕ+) (b : ℕ) (x y : Paper.Lattice N) where
  cover : Finset (Site (N*2:ℕ+).val)
  sites : ℕ→Site (N*2:ℕ+).val
  offsets : ℕ→Index
  len : ℕ
  first : sites 0=Paper.fineSite x
  last : sites len=Paper.fineSite y
  move : ∀ i<len,torusShift (N*2:ℕ+).val (sites i) (offsets i)=sites (i+1)
  step : ∀ i<len,indexNatLength (offsets i)≤1
  complete : ∀ i≤len,sites i ∈ cover.biUnion (fun c=>actualSiteBall b c)

variable (N : ℕ+)

/-- An actual grouped/path occurrence weight bound with fixed spare σ
implies uniform exponential cut at the actual physical root separation.
Each path in a grouped coefficient retains the complete union support. -/
theorem actual_connected_spare_bound {I : Type*} (a δ η σ B : ℝ)
    (ha : 0<a) (hη : 0<η) (hσ : 0≤σ)
    (b : ℕ) (x y : Paper.Lattice N) (j : Fin 4)
    (hsep : δ≤|Paper.position a y j-Paper.position a x j|)
    (hx : |Paper.position a x j|≤a*(N.val:ℝ)/2-η)
    (hy : |Paper.position a y j|≤a*(N.val:ℝ)/2-η)
    (p : I→FineConnectedPath N b x y) (c : I→ℂ)
    (hweights : Summable (fun i=>‖c i‖*Real.exp (σ*((p i).cover.card:ℝ))))
    (hB : (∑' i,‖c i‖*Real.exp (σ*((p i).cover.card:ℝ)))≤B) :
    Summable c ∧
      ‖∑' i,c i‖≤B*Real.exp (-σ*(2*min δ (2*η)/(a*(2*(b:ℝ)+1)))) := by
  let d := 2*min δ (2*η)/(a*(2*(b:ℝ)+1))
  let w : I→ℝ := fun i=>‖c i‖*Real.exp (σ*((p i).cover.card:ℝ))
  have hd (i : I) : d≤((p i).cover.card:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<a*(2*(b:ℝ)+1))).mpr
    have hp := actual_separated_cover_charge N a δ η ha hη x y j hsep hx hy b
      (p i).cover (p i).sites (p i).offsets (p i).len (p i).first (p i).last
      (p i).move (p i).step (p i).complete
    nlinarith only [hp]
  have hb (i : I) : ‖c i‖ ≤ Real.exp (-σ*d)*w i := by
    have hprice : Real.exp (-σ*((p i).cover.card:ℝ)) ≤ Real.exp (-σ*d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd i) (neg_nonpos.mpr hσ))
    calc
      ‖c i‖ = Real.exp (-σ*((p i).cover.card:ℝ))*w i := by
        unfold w
        rw [neg_mul,Real.exp_neg]
        field_simp [Real.exp_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hprice (by positivity)
  have hs : Summable (fun i=>Real.exp (-σ*d)*w i) := hweights.mul_left _
  refine ⟨Summable.of_norm_bounded hs hb,?_⟩
  calc
    ‖∑' i,c i‖≤ ∑' i,Real.exp (-σ*d)*w i := tsum_of_norm_bounded hs.hasSum hb
    _ = Real.exp (-σ*d)*(∑' i,w i) := tsum_mul_left
    _ ≤ Real.exp (-σ*d)*B := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

end
end Step17Source.Occupied.ConnectedTop

#print axioms Step17Source.Occupied.ConnectedTop.actual_connected_spare_bound
