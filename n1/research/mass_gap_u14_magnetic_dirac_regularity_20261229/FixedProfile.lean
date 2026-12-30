import Regularity.LowerIntegral

/-!
# Simultaneous fine-box times and the magnetic response to every fixed active pair
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

theorem fixed_response (l : Continuous f) (r : Continuous g)
    (d : ∀ x ∈ box, 0 ≤ f x) (v : ∀ x ∈ box, 0 ≤ g x)
    (d' : ∃ x ∈ box, 0 < f x) (v' : ∃ x ∈ box, 0 < g x) :
    ∃ R : ℝ, commonLower (asProfile l) (asProfile r) R ∧
    ∀ p : PatchChoice, ∃ M : ℕ, 0 < M ∧ ∃ J : ℕ,
    ∀ (S : MagneticScales) (Y : Boxes S) (i j : ℕ), J ≤ j →
      certified (Y.fixed i j) f g (price (Y.fixed i j) p M R) := by
  obtain ⟨a,ha,y⟩ := d'
  obtain ⟨b,hb,t⟩ := v'
  obtain ⟨R,w⟩ := simultaneous_lower (h:=asProfile l) (k:=asProfile r)
    ⟨fun x => d x x.property,⟨⟨a,ha⟩,y⟩⟩ ⟨fun x => v x x.property,⟨⟨b,hb⟩,t⟩⟩
  refine ⟨R,w,fun p => ?_⟩
  obtain ⟨M,m,J,h⟩ := boxes_onset p (asProfile l) (asProfile r) (half_pos w.1)
  exact ⟨M,m,J,fun S Y i j a =>
    local_sector (fixed_even Y i j) l r d v m w (h S Y i j a)⟩

#print axioms XuGap.MagneticGrid.Regularity.fixed_response

end XuGap.MagneticGrid.Regularity
