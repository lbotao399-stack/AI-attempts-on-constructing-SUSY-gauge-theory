import Su2Spatial.Extraction

/-! The nested eventual statements allow the required spatial length to depend on temperature. Both the iterated limit and the associated filter limit are proved. -/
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

def zeroTemperature (R : ℕ → ℕ → FixedRegulator) (m : ℝ) (P : BoxTest) : ℂ :=
  limUnder atTop (fun t => spatialRead (R t) m P)

def zeroPair (R : ℕ → ℕ → FixedRegulator) (m : ℝ) (P Q : BoxTest) : ℂ :=
  zeroTemperature R m (fun s => reflected s (P s) * Q s)

theorem nested_limit {X : ℕ → ℕ → ℂ} {w : ℕ → ℂ} {z : ℂ}
    (h : ∀ t, Tendsto (X t) atTop (𝓝 (w t))) :
    Tendsto w atTop (𝓝 z) ↔
      Tendsto (fun p : ℕ × ℕ => X p.1 p.2) (atTop.curry atTop) (𝓝 z) := by
  rw [Metric.tendsto_nhds,Metric.tendsto_nhds]
  constructor
  · intro ht ε hε
    apply eventually_curry_iff.mpr
    filter_upwards [ht _ (half_pos hε)] with t ht'
    filter_upwards [Metric.tendsto_nhds.mp (h t) _ (half_pos hε)] with j hj
    exact (dist_triangle (X t j) (w t) z).trans_lt ((add_lt_add hj ht').trans_eq (add_halves ε))
  intro ht ε hε
  filter_upwards [eventually_curry_iff.mp (ht _ (half_pos hε))] with t ht'
  exact lt_of_le_of_lt (le_of_tendsto ((h t).dist tendsto_const_nhds)
    (ht'.mono fun _ hj => hj.le)) (half_lt_self hε)

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem commonThermal.converges (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) :
    Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P)) := by
  suffices he : CauchySeq (fun t => spatialRead (R t) m P) from he.tendsto_limUnder
  induction h with
  | zero =>
    simp only [spatialRead,Pi.zero_apply,testIntegral,testDensity,map_zero,mul_zero,zero_div,
      integral_zero]
    exact cauchySeq_const _
  | word c x ha hb _ =>
    obtain ⟨f,hf,⟨M,hM⟩,he⟩ := cell_coordinates ha hb
    apply Filter.Tendsto.cauchySeq
    apply (hc b _ x f hf ⟨M,hM⟩).tendsto_limUnder.congr'
    filter_upwards [hs.large b] with t ht
    refine tendsto_nhds_unique_of_eventuallyEq (cell_patch_limit (hs.words t) x hf hM)
      ((hs.words t) b _ x c ha.1 hb).tendsto_limUnder ?_
    filter_upwards [ht] with j hj
    rw [he _ hj]
    rfl
  | add h g hf hg =>
    apply Filter.Tendsto.cauchySeq
    apply (hf.tendsto_limUnder.add hg.tendsto_limUnder).congr
    intro t
    simpa only [one_smul,one_mul] using
      ((hs.words t).linear h.spatial g.spatial 1 1).symm

theorem commonThermal.joint (hc : commonThermal R m) (hs : spatialFamily R β m)
    (h : cellTest b P) :
    Tendsto (fun p : ℕ × ℕ => testIntegral (R p.1 p.2) m (P (R p.1 p.2)) Set.univ)
      (atTop.curry atTop) (𝓝 (zeroTemperature R m P)) :=
  (nested_limit (X:=fun t j => testIntegral (R t j) m (P (R t j)) Set.univ)
    (fun t => (hs.words t).converges h.spatial)).mp (hc.converges hs h)

end Thermal.Su2Construction
end
