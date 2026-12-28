import MeshMonotone

/-!
# Exact finite expansion with every weight and both labels unchanged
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
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}
open Metric
variable {f g : MagCoord → ℝ}

variable (b : Micro S)

theorem raw_add (f g : MagCoord → ℝ) :
    rawMass b (f+g) = rawMass b f + rawMass b g := by
  apply Subtype.ext
  funext U
  apply ContinuousLinearMap.ext
  intro u
  change chiralSum b.mass (testAt b.side (f+g)) u =
    chiralSum b.mass (testAt b.side f) u + chiralSum b.mass (testAt b.side g) u
  simp only [chiral_action,testAt,Pi.add_apply,Complex.ofReal_add,add_smul,
    sum_add_distrib,smul_add]

theorem raw_scale (r : ℝ) (f : MagCoord → ℝ) :
    rawMass b (fun x => r * f x) = (r:ℂ) • rawMass b f := by
  apply Subtype.ext
  funext U
  apply ContinuousLinearMap.ext
  intro u
  change chiralSum b.mass (testAt b.side (fun x => r*f x)) u =
    (r:ℂ) • chiralSum b.mass (testAt b.side f) u
  simp only [chiral_action,testAt,Complex.ofReal_mul,mul_smul,←smul_sum]
  exact smul_comm _ _ _

theorem raw_weighted {ι : Type} (a : ι → ℝ) (P : ι → MagCoord → ℝ)
    (s : Finset ι) :
    rawMass b (fun x => ∑ u ∈ s, a u * P u x) = ∑ u ∈ s, (a u:ℂ) • rawMass b (P u) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    apply Subtype.ext
    funext U
    apply ContinuousLinearMap.ext
    intro u
    change chiralSum b.mass (testAt b.side (fun _ => 0)) u = 0
    simp [chiral_action,testAt]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (raw_add b (fun x => a i * P i x) (fun x => ∑ u ∈ s, a u * P u x)).trans
      (congrArg₂ (· + ·) (raw_scale b _ _) ih)

theorem test_weighted (a e : FlatSite n → ℝ) :
    testPair b (interpolate a) (interpolate e) =
      ∑ u, ∑ i, a u * e i * testPair b (meshCell n (meshPoint u)) (meshCell n (meshPoint i)) := by
  unfold testPair interpolate
  rw [raw_weighted b a (fun u => meshCell n (meshPoint u)),
    raw_weighted b e (fun i => meshCell n (meshPoint i))]
  simp only [_root_.map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mul_sum,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.raw_add
#print axioms XuGap.MagneticGrid.raw_scale
#print axioms XuGap.MagneticGrid.raw_weighted
#print axioms XuGap.MagneticGrid.test_weighted
