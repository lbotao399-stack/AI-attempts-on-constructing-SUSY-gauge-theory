import Su2Spatial.Quasilocal

/-! No new extraction is made in passing to the norm closure. For a spatially varying approximation the comparison with the limiting readings uses both inner limits separately. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem spatialFamily.controls (hs : spatialFamily R β m) (t : ℕ) :
    controlledCells atTop (R t) m := by
  intro b X hX
  obtain ⟨M,hM,hb⟩ := hX.spatial.uniform m (hs.time t) (hs.inner t)
  exact ⟨M,hM,.of_forall hb⟩

theorem spatialFamily.nested (hs : spatialFamily R β m) :
    controlledCells (atTop.curry atTop) (fun p : ℕ × ℕ => R p.1 p.2) m := by
  intro b X hX
  obtain ⟨M,hM,hb⟩ := hX.cost m
  exact ⟨M,hM,eventually_curry_iff.mpr
    ((hs.large b).mono fun _ ht => ht.mono fun _ hj => hb _ hj)⟩

theorem spatialFamily.extended (hs : spatialFamily R β m) (hm : 0 < m) (hu : m ≤ 1)
    (h : quasilocal m P) (t : ℕ) :
    Tendsto (fun j => testIntegral (R t j) m (P (R t j)) Set.univ) atTop
      (𝓝 (spatialRead (R t) m P)) := by
  suffices he : CauchySeq (fun j => testIntegral (R t j) m (P (R t j)) Set.univ)
    from he.tendsto_limUnder
  apply uniform_cauchy
  intro ε hε
  have hf := h (hs.controls t)
  obtain ⟨b,X,hX,hx⟩ := hf.near ε hε
  refine ⟨_,(hs.words t).cauchy hX.spatial,?_⟩
  filter_upwards [hx] with j hj
  exact (integral_difference hm hu le_rfl Set.univ (hf.finite _) (hX.spatial.finite _ m)).trans_lt hj

theorem commonThermal.extended (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) :
    Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P)) := by
  suffices he : CauchySeq (fun t => spatialRead (R t) m P) from he.tendsto_limUnder
  apply uniform_cauchy
  intro ε hε
  have hf := h hs.nested
  obtain ⟨b,X,hX,hx⟩ := hf.near (ε/2) (half_pos hε)
  refine ⟨_,(hc.converges hs hX).cauchySeq,?_⟩
  filter_upwards [eventually_curry_iff.mp hx] with t ht
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((hs.extended hm hu h t).sub ((hs.words t).converges hX.spatial)).norm
  filter_upwards [ht] with j hj
  exact ((integral_difference hm hu le_rfl Set.univ (hf.finite _) (hX.spatial.finite _ m)).trans_lt hj).le

theorem commonThermal.extendedJoint (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) (h : quasilocal m P) :
    Tendsto (fun p : ℕ × ℕ => testIntegral (R p.1 p.2) m (P (R p.1 p.2)) Set.univ)
      (atTop.curry atTop) (𝓝 (zeroTemperature R m P)) :=
  (nested_limit (X:=fun t j => testIntegral (R t j) m (P (R t j)) Set.univ)
    (hs.extended hm hu h)).mp (hc.extended hs hm hu h)

end Thermal.Su2Construction
end
