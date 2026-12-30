import Regularity.PhysicalPeriod

/-!
# Exact test restrictions, mass normalization and periodic cell integrals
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

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

theorem unit_closed {x : Vec} (h : x ∈ unitCell) : x ∈ box := by
  constructor
  · intro i
    exact (h i (Set.mem_univ i)).1
  · intro i
    exact (h i (Set.mem_univ i)).2.le

theorem period_volume (v : 0 < d) (q : fits d f) :
    d^4 * (∫ y, periodize d f y ∂unitMeasure) = ∫ x, f x := by
  rw [←physical_volume v q]
  apply congrArg (fun r : ℝ => d^4*r)
  exact setIntegral_congr_fun (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))
    (fun _ h => same_on_box v q (unit_closed h))

theorem period_pair (v : 0 < d) (h : fits d f) (j : fits d g) :
    d^8 * (∫ y, periodize d f y ∂unitMeasure) * (∫ y, periodize d g y ∂unitMeasure) =
      (∫ x, f x) * ∫ x, g x := by
  rw [←period_volume v h,←period_volume v j]
  ring

theorem period_samples (v : 0 < d) (q : fits d f) (n : ℕ) [NeZero n] :
    testAt n (periodize d f) = fun i => f (physicalPoint d (unitSite i)) := by
  funext i
  exact same_on_box v q (location (i,0)).property

theorem period_pos (p : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ periodize d f x := by
  intro x
  exact tsum_nonneg (fun _ => p _)

theorem period_hit (v : 0 < d) (q : fits d f) (w : f a ≠ 0) :
    periodize d f (embedPoint d a) = f a := by
  have h := central_embedding (q _ (subset_tsupport f w))
  rw [same_on_box v q h.closed,physicalTest,Function.comp_apply,recover_physical v]

#print axioms XuGap.MagneticGrid.Regularity.unit_closed
#print axioms XuGap.MagneticGrid.Regularity.period_volume
#print axioms XuGap.MagneticGrid.Regularity.period_pair
#print axioms XuGap.MagneticGrid.Regularity.period_samples
#print axioms XuGap.MagneticGrid.Regularity.period_pos
#print axioms XuGap.MagneticGrid.Regularity.period_hit

end XuGap.MagneticGrid.Regularity
