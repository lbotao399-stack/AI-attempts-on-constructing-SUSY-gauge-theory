import MeshAnchor

/-!
# All continuous nonnegative separated tests, without assuming distributional convergence
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l₀ : Filter α} {P : Separated I E} {M : MovingProbes P l₀}
    [l₀.NeBot] (a₀ : CoverMotion M atTop k) (T : AtCenters L k) (hz : z₀ ∈ offPeriods)
    (U : Sampler f) (V : Sampler g) (sep : tsupport f ×ˢ tsupport g ⊆ offPeriods)
theorem limits_from_brackets {ι : Type*} {ν : Filter ι} {q : ι → ℝ} {u : ℝ}
    {a b : ℕ → ℝ} {F G : ℕ → ι → ℝ}
    (s : ∀ m t, F m t ≤ q t ∧ q t ≤ G m t)
    (f : ∀ᶠ m in atTop, Tendsto (F m) ν (𝓝 (a m)) ∧ Tendsto (G m) ν (𝓝 (b m)))
    (p : Tendsto a atTop (𝓝 u)) (r : Tendsto b atTop (𝓝 u)) : Tendsto q ν (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨m,hm,h⟩ := (f.and (p.eventually (lt_mem_nhds hy))).exists
    filter_upwards [hm.1.eventually (lt_mem_nhds h)] with t ht
    exact ht.trans_le (s m t).1
  intro y hy
  obtain ⟨m,hm,h⟩ := (f.and (r.eventually (gt_mem_nhds hy))).exists
  filter_upwards [hm.2.eventually (gt_mem_nhds h)] with t ht
  exact (s m t).2.trans_lt ht

include a₀ T sep in
theorem transferred_test (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f) (pg : isPeriodic g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun t => testPair (L.stage t) f g) inOrder
      (𝓝 ((L.value / profiles S (3^p.j)) * (profileMass S f * profileMass S g))) := by
  obtain ⟨U⟩ := sampler_exists cf
  obtain ⟨V⟩ := sampler_exists cg
  obtain ⟨z,hz⟩ := offPeriods_connected.nonempty
  have y : Tendsto (fun m => (k m z).re) atTop (𝓝 (L.value / profiles S (3^p.j))) :=
    (Complex.continuous_re.tendsto _).comp (winding_anchor L a₀ T hz)
  have e := sampled_values L a₀ T hz U V sep
  apply limits_from_brackets
    (F:=fun m t => sampledTest U V false m (L.stage t))
    (G:=fun m t => sampledTest U V true m (L.stage t))
    (fun m t => sampled_bounds U V pf pg hf hg m (L.stage t)) _
    (y.mul (sampled_limit U V S false cf cg pf pg))
    (y.mul (sampled_limit U V S true cf cg pf pg))
  exact e.mono fun _ h => ⟨(h false).1,(h true).1⟩

include a₀ T sep in
theorem transferred_complex (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Tendsto (fun t => rawRead (L.stage t) (rawMass (L.stage t) f) (rawMass (L.stage t) g))
      inOrder (𝓝 (↑(L.value / profiles S (3^p.j) * (profileMass S f * profileMass S g)):ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (transferred_test L a₀ T sep cf cg pf pg hf hg)).congr'
  filter_upwards with t
  simp only [Function.comp_def,testPair,read_original _ _ _ hf hg,Complex.ofReal_re]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.limits_from_brackets
#print axioms XuGap.MagneticGrid.transferred_test
#print axioms XuGap.MagneticGrid.transferred_complex
