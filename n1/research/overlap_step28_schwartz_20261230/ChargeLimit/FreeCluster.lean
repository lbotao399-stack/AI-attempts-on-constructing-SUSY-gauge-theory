import ChargeLimit.FreeWindow

/-! The reflected square of the charged determinant clusters at
large Euclidean separation, after smearing. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Free

def weighted (g : Test) (s : ℝ) (p : Double) :=
  weight g p.1 * weight g p.2 * resolved s p

def doubleMean (g : Test) (t : ℝ) : ℂ :=
  ∫ p : Double, weight g p.1 * weight g p.2 * doubled t p

lemma weighted_support {g : Test} {p : Double} (hn : p ∉ support4 g) (s : ℝ) :
    weighted g s p = 0 := by
  by_cases hp : p.1 ∈ region g
  · have hq : p.2 ∉ region g := fun h => hn ⟨hp,h⟩
    simp [weighted,weight_support hq]
  · simp [weighted,weight_support hp]

lemma weighted_zero (g : Test) (p : Double) :
    weighted g 0 p = integrand g p.1 * integrand g p.2 := by
  rw [weighted,resolved_zero,integrand,integrand]
  ring

lemma mean_zero (g : Test) : (∫ p, weighted g 0 p) = mean g * mean g := by
  simp_rw [weighted_zero]
  rw [Measure.volume_eq_prod Pair Pair,integral_prod_mul]
  rfl

variable {g : Test} (h : Probe g)
include h

lemma Probe.weighted_continuous {u : Set ℝ} (hs : u ×ˢ support4 g ⊆ safe) :
    ContinuousOn (Function.uncurry (weighted g)) (u ×ˢ univ) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases hm : z.2 ∈ support4 g
  · have hw : Continuous (fun y : Param => weight g y.2.1 * weight g y.2.2) :=
      ((weight_continuous g).comp (by fun_prop)).mul ((weight_continuous g).comp (by fun_prop))
    exact hw.continuousAt.mul (resolved_continuous h (hs ⟨hz.1,hm⟩) hm)
  · apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd (p:=z)).preimage_mem_nhds
      (h.compact4.isClosed.isOpen_compl.mem_nhds hm)] with y hy
    exact weighted_support hy _

theorem Probe.cluster : Tendsto (doubleMean g) atTop (𝓝 (mean g * mean g)) := by
  obtain ⟨u,hu,h0,hs⟩ := h.window
  have hc := continuousOn_integral_of_compact_support (μ:=volume)
    h.compact4 (h.weighted_continuous hs) (fun s _ _ h' => weighted_support h' s)
  have ht := (hc.continuousAt (hu.mem_nhds h0)).tendsto.comp
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mean_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  change (∫ p, weighted g t⁻¹ p) = doubleMean g t
  simp_rw [weighted,resolved_at ht]
  rfl

end ChargeLimit.Free
