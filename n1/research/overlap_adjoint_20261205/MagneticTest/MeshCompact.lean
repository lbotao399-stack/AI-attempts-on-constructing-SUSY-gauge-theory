import MeshAverage

/-!
# Common Ward reading on the compact set of contributing center pairs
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
include a₀ T hz sep in
theorem compact_agreement :
    ∀ᶠ m in atTop, ∀ B : Bool, centersAgree L (m:=m) (U.coeff B) (V.coeff B) (k m z₀) := by
  obtain ⟨δ,hδ,e⟩ := buffer_exists sep
  have c : IsCompact (cthickening δ (nearProfile f ×ˢ nearProfile g)) :=
    ((near_compact f).prod (near_compact g)).cthickening
  filter_upwards [T _ c e,constant_compact a₀ hz c e,
    mesh_resolution.eventually (gt_mem_nhds one_pos),
    mesh_resolution.eventually (gt_mem_nhds hδ)] with m hm j h₁ h₂
  intro B x y u t
  have hx := buffer_point (f:=f) (g:=g) h₁.le h₂.le x y
    (U.within B _ (meshPoint x)) (V.within B _ (meshPoint y)) u t
  rw [←j _ hx]
  exact hm x y hx

def sampledMass (S : MagneticScales) (U : Sampler f) (V : Sampler g) (B : Bool) (m : ℕ) :=
  profileMass S (U.read B (m+3))*profileMass S (V.read B (m+3))

def sampledTest (U : Sampler f) (V : Sampler g) (B : Bool) (m : ℕ) (b : Micro S) :=
  testPair b (U.read B (m+3)) (V.read B (m+3))

omit [l₀.NeBot] in
theorem sampled_limit (S : MagneticScales) (B : Bool) (cf : Continuous f) (cg : Continuous g)
    (pf : isPeriodic f) (pg : isPeriodic g) :
    Tendsto (sampledMass S U V B) atTop (𝓝 (profileMass S f * profileMass S g)) :=
  (mesh_converges U B cf pf S).mul (mesh_converges V B cg pg S)

include a₀ T hz sep in
theorem sampled_values :
    ∀ᶠ m in atTop, ∀ B : Bool,
      Tendsto (fun t => sampledTest U V B m (L.stage t)) inOrder
        (𝓝 ((k m z₀).re * sampledMass S U V B m)) ∧
      (k m z₀).im * sampledMass S U V B m = 0 := by
  filter_upwards [compact_agreement L a₀ T hz U V sep] with m h
  exact fun B => ⟨average_value L _ _ _ (h B),weighted_zero_imaginary L _ _ _ (h B)⟩

omit [l₀.NeBot] in
theorem sampled_bounds (pf : isPeriodic f) (pg : isPeriodic g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (m : ℕ) (b : Micro S) :
    sampledTest U V false m b ≤ testPair b f g ∧ testPair b f g ≤ sampledTest U V true m b :=
  ⟨test_mono b (sampler_nonneg U _ (by omega : 2 < m+3) hf)
    (sampler_nonneg V _ (by omega : 2 < m+3) hg) (below_test U (by omega) pf)
      (below_test V (by omega) pg),
    test_mono b hf hg (above_test U (by omega : 2 < m+3) pf)
      (above_test V (by omega : 2 < m+3) pg)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.compact_agreement
#print axioms XuGap.MagneticGrid.sampled_limit
#print axioms XuGap.MagneticGrid.sampled_values
#print axioms XuGap.MagneticGrid.sampled_bounds
