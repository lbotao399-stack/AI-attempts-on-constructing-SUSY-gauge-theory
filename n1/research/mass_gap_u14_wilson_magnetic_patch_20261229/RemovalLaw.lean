import WilsonPatch.StableLimits
import WilsonPatch.OriginalTail

/-!
# Simultaneous signed estimates on all allowed magnetic boxes
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def stable (p : PatchChoice) (b : Micro S) (s : Set (Config b.side)) : Prop :=
  0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
  0 < (∫ U in sᶜ, pfDensity b U ∂linkMeasure b.side).re ∧
  negligible p b s ∧
  ∀ f g : MagCoord → ℝ, unitTest (testAt b.side f) → unitTest (testAt b.side g) →
    ‖outsideValues p b f g s - originalValues p b f g‖ ≤
      4*exp (-(b.side:ℝ)^4) * ‖originalValues p b f g‖

theorem preserve (e : Even b.side) (m : 0 < M) (a : fineTime p M b.side) (q : b.β ≤ B*(b.side:ℝ)^2)
    (t : 2 ≤ b.side) (z : MeasurableSet s)
    (h : ∀ A ∈ s, action A ≤ thresholdEnergy (commonCost p M B) b.side) : stable p b s := by
  have x := (vacuum_budget (b:=b) (p:=p) m a q).positive
  have y := (pair_budget (b:=b) (p:=p) m a q).positive
  have g := variation_tail (p:=p) e m a q t z h
  refine ⟨x,y,?_,g,fun _ _ i j => both_errors e z g x i j⟩
  rw [outside_denominator e z,Complex.ofReal_re]
  exact (removal_vacuum e g x).2.2

theorem low_removal (p : PatchChoice) (B : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
    ∀ {S : MagneticScales} (b : Micro S), b.side = 32*3^i*3^l → b.β ≤ B*(b.side:ℝ)^2 →
    ∀ s : Set (Config b.side), MeasurableSet s →
      (∀ A ∈ s, action A ≤ thresholdEnergy K b.side) → stable p b s := by
  obtain ⟨M,m,L,g⟩ := onset p 2
  refine ⟨commonCost p M B,L,?_⟩
  intro i l r S b h q s z u
  have a : fineTime p M b.side ∧ 2 ≤ b.side := h.symm ▸ g i l r
  have e : Even b.side := h.symm ▸ (((by decide : Even 32).mul_right _).mul_right _)
  exact preserve e m a.1 q a.2 z u

theorem original_boxes (p : PatchChoice) (B : ℝ) :
    ∃ K : ℝ, ∃ J : ℕ, ∀ {S : MagneticScales} (Y : Boxes S) (l j : ℕ), J ≤ j →
      let b := Y.fixed l j
      b.β ≤ B*(b.side:ℝ)^2 → ∀ s : Set (Config b.side), MeasurableSet s →
        (∀ A ∈ s, action A ≤ thresholdEnergy K b.side) → stable p b s := by
  obtain ⟨K,J,v⟩ := low_removal p B
  refine ⟨K,J,?_⟩
  intro S Y l j p
  have a := Y.deeper.id_le j
  apply v Y.i (periodIndex S.x Y.i + Y.k * Y.N j)
  · exact (p.trans a).trans ((Nat.le_mul_of_pos_left _ Y.kpos).trans (Nat.le_add_left _ _))
  change S.n*(3^Y.k)^(Y.N j) = _
  rw [Y.side,←pow_mul,mul_assoc,←pow_add]

#print axioms XuGap.MagneticGrid.WilsonPatch.stable
#print axioms XuGap.MagneticGrid.WilsonPatch.preserve
#print axioms XuGap.MagneticGrid.WilsonPatch.low_removal
#print axioms XuGap.MagneticGrid.WilsonPatch.original_boxes

end XuGap.MagneticGrid.WilsonPatch
