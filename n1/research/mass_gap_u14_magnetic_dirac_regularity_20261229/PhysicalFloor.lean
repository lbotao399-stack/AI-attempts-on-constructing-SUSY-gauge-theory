import Regularity.PhysicalBox

/-!
# A physical profile dominates one common shrinking periodic cap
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

theorem physical_dist (p : 0 < d) (x y : Vec) :
    dist (physicalPoint d y) x = d * dist y (embedPoint d x) := by
  calc
    _ = dist (physicalPoint d y) (physicalPoint d (embedPoint d x)) := by rw [recover_physical p]
    _ = _ := by
      rw [dist_eq_norm,dist_eq_norm,physicalPoint,physicalPoint,←smul_sub,sub_sub_sub_cancel_right,
        norm_smul,Real.norm_eq_abs,abs_of_pos p]

def patchValue (f : Vec → ℝ) (a : Vec) (s ρ : ℝ) : Prop :=
  0 < s ∧ 0 < ρ ∧ ∀ x, dist x a ≤ ρ → s ≤ f x

theorem positive_patch (h : Continuous f) (v : 0 < f a) :
    ∃ s ρ, patchValue f a s ρ := by
  obtain ⟨r,w,g⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x:=a)) (f a/2) (half_pos v)
  refine ⟨_,_,half_pos v,half_pos w,fun x h' => ?_⟩
  have q := g (h'.trans_lt (half_lt_self w))
  rw [Real.dist_eq,abs_lt] at q
  linarith

theorem patchValue.shrink (h : patchValue f a t R) (v : 0 < ρ) (w : ρ ≤ R) :
    patchValue f a t ρ := ⟨h.1,v,fun _ e => h.2.2 _ (e.trans w)⟩

theorem physical_cap (e : patchValue f a t ρ) (p : ∀ x, 0 ≤ f x) (q : 4*‖a‖ < d)
    (w : 4*ρ < d) (y : Vec) (v : y ∈ box) :
    t * cap (embedPoint d a) (ρ/d) y ≤ physicalTest d f y := by
  by_cases z : cap (embedPoint d a) (ρ/d) y = 0
  · rw [z,mul_zero]
    exact p _
  have k : 0 < d := by linarith [e.2.1]
  have b := central_cap (div_pos e.2.1 k) ((div_lt_iff₀ k).mpr (by linarith))
    (central_embedding q) v z
  refine (mul_le_of_le_one_right e.1.le (cap_bounds _ _ _).2).trans (e.2.2 _ ?_)
  rw [physical_dist k,mul_comm]
  exact (le_div_iff₀ k).mp b

#print axioms XuGap.MagneticGrid.Regularity.physical_dist
#print axioms XuGap.MagneticGrid.Regularity.patchValue
#print axioms XuGap.MagneticGrid.Regularity.positive_patch
#print axioms XuGap.MagneticGrid.Regularity.patchValue.shrink
#print axioms XuGap.MagneticGrid.Regularity.physical_cap

end XuGap.MagneticGrid.Regularity
