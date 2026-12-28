import RawBilinear

/-!
# Cutoff first on each fixed period with period-dependent estimates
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
def inOrder : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

instance : inOrder.NeBot := by
  rw [Filter.neBot_iff]
  intro e
  have h : ∀ᶠ _ : ℕ × ℕ in inOrder, False := by simp [e]
  have u : ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℕ in atTop, False := h
  exact u.exists.choose_spec.exists.choose_spec

theorem through_order {X : Type*} [TopologicalSpace X]
    {f : ℕ × ℕ → X} {g : ℕ → X} {z : X}
    (fine : ∀ i, Tendsto (fun j => f (i,j)) atTop (𝓝 (g i)))
    (big : Tendsto g atTop (𝓝 z)) : Tendsto f inOrder (𝓝 z) := by
  intro s a
  obtain ⟨t,u,o,h⟩ := mem_nhds_iff.mp a
  refine Filter.mem_curry_iff.mpr ?_
  filter_upwards [big.eventually (o.eventually_mem h)] with i hi
  filter_upwards [(fine i).eventually (o.eventually_mem hi)] with j hj
  exact u hj

def OrderedBoxes.stage (L : OrderedBoxes v w d A l) (t : ℕ × ℕ) :=
  A.fixed (l (L.ψ t.1)) (L.φ t.2)

def OrderedBoxes.regulator (L : OrderedBoxes v w d A l) (t : ℕ × ℕ) :=
  A.physical (l (L.ψ t.1)) (L.φ t.2)

theorem stages_available : ∀ᶠ t in inOrder, available v w d (L.stage t) :=
  Filter.eventually_curry_iff.mpr (Eventually.of_forall (fun i =>
    L.fine.tendsto_atTop.eventually (L.base.holds (L.ψ i))))

theorem stage_spacing : Tendsto (fun t => (L.stage t).spacing) inOrder (𝓝 0) :=
  through_order (fun i => (same_geometry L (L.ψ i)).2.1) tendsto_const_nhds

theorem stage_quotient :
    Tendsto (fun t => (L.stage t).quotient (3^p.j)) inOrder (𝓝 L.value) :=
  through_order (fun i => ratio_inner L (L.ψ i)) (ratio_outer L)

theorem stage_piece (D : LocalReadings L c) (u : c.centers × c.centers) :
    Tendsto (fun t => rawRead (L.stage t)
      (rawMass (L.stage t) (c.localProbe (3^p.j) 0 u.1.val))
      (rawMass (L.stage t) (c.localProbe (3^p.j) π u.2.val))) inOrder (𝓝 (D.out u)) := by
  simp_rw [read_original _ _ _ (fun x => (local_range c _ _ u.1.property x).1)
    (fun y => (local_range c _ _ u.2.property y).1)]
  exact through_order (fun i => D.limit.1 u (L.ψ i)) (D.limit.2 u)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.through_order
#print axioms XuGap.MagneticGrid.stages_available
#print axioms XuGap.MagneticGrid.stage_spacing
#print axioms XuGap.MagneticGrid.stage_quotient
#print axioms XuGap.MagneticGrid.stage_piece
