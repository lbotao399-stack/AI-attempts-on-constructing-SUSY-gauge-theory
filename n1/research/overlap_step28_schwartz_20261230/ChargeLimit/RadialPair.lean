import ChargeLimit.TubeFunction
import D4Bridge.TestComplete

/-! Joint continuity of the radial cutoff reading. A pointwise
Schwartz limit only yields the uniform bound needed for a compact
family after the uniform boundedness argument. -/
noncomputable section
open Paper Filter SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : 𝓢(V,ℂ) →L[ℂ] ℂ) (g : 𝓢(V,ℂ))

theorem radial_pair_seq {r : ℕ → ℝ} {a : ℝ} (hr : Tendsto r atTop (𝓝 a))
    {v : ℕ → 𝓢(V,ℂ)} {w : 𝓢(V,ℂ)} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => F (radial g (v n) (r n))) atTop (𝓝 (F (radial g w a))) := by
  letI := XuGap.NativeSchwartz.test_barrelled V
  let L := fun n => F.comp (multiplier (r n • ContinuousLinearMap.id ℝ V) g)
  have ht (p) : Tendsto (fun n => L n p) atTop (𝓝 (F (radial g p a))) :=
    ((F.continuous.comp (continuous_radial g p)).tendsto a).comp hr
  have hb := PolynormableSpace.banach_steinhaus (𝓕:=L)
    (fun p => (ht p).isVonNBounded_range ℂ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U,hU,hd⟩ := Metric.equicontinuousAt_iff_pair.mp (hb.equicontinuous w) (ε/2) (half_pos hε)
  filter_upwards [hv hU,Metric.tendsto_nhds.mp (ht w) (ε/2) (half_pos hε)] with n hn h
  have hs := hd _ hn _ (mem_of_mem_nhds hU) n
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs h).trans_eq (add_halves ε))

theorem radial_pair_at {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {r : A → ℝ} {v : A → 𝓢(V,ℂ)} {x : A} (hr : ContinuousAt r x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => F (radial g (v y) (r y))) x := by
  apply tendsto_iff_seq_tendsto.mpr
  exact fun u hu => radial_pair_seq F g (hr.tendsto.comp hu) (hv.tendsto.comp hu)

end ChargeLimit.Tubes
