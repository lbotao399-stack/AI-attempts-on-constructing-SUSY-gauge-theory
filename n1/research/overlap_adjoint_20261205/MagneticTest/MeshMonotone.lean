import MeshUniform

/-!
# Positive order on both insertions in the unaltered microscopic quotient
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

def testPair (b : Micro S) (f g : MagCoord → ℝ) :=
  (rawRead b (rawMass b f) (rawMass b g)).re

theorem raw_sub (f g : MagCoord → ℝ) :
    rawMass b (f-g) = rawMass b f - rawMass b g := by
  apply Subtype.ext
  funext U
  apply ContinuousLinearMap.ext
  intro u
  change chiralSum b.mass (testAt b.side (f-g)) u =
    chiralSum b.mass (testAt b.side f) u - chiralSum b.mass (testAt b.side g) u
  simp only [chiral_action,testAt,Pi.sub_apply,Complex.ofReal_sub,sub_smul,
    sum_sub_distrib,smul_sub]

theorem test_positive (a : ∀ x, 0 ≤ f x) (d : ∀ x, 0 ≤ g x) :
    0 ≤ testPair b f g := by
  rw [testPair,read_original b f g a d,Complex.ofReal_re,localRatio]
  refine div_nonneg (integral_nonneg fun U => mul_nonneg (gauge_positive _ _)
    ?_) (integral_nonneg (density_nonneg b.vac))
  obtain ⟨_,p,e⟩ := plus_choice b.side
  obtain ⟨_,q,h⟩ := fine_choice U
  rw [pieceRead,e,h]
  exact (bare_positive p q (fun t => a (unitSite t)) (fun t => d (unitSite t)) b.mass).1

theorem test_mono {u v : MagCoord → ℝ} (a : ∀ x, 0 ≤ f x) (d : ∀ x, 0 ≤ g x)
    (p : ∀ x, f x ≤ u x) (q : ∀ x, g x ≤ v x) :
    testPair b f g ≤ testPair b u v := by
  have s := test_positive b (f:=u-f) (fun x => sub_nonneg.mpr (p x)) d
  have t := test_positive b (f:=u) (g:=v-g) (fun x => (a x).trans (p x))
    (fun x => sub_nonneg.mpr (q x))
  rw [testPair,raw_sub,_root_.map_sub (rawRead b),LinearMap.sub_apply,Complex.sub_re,sub_nonneg] at s
  rw [testPair,raw_sub,_root_.map_sub (rawRead b (rawMass b u)),Complex.sub_re,sub_nonneg] at t
  exact s.trans t

theorem actual_test (K : ℕ) : testPair b (unitProbe K 0) (unitProbe K π) = b.quotient K := by
  rw [testPair,read_original b (unitProbe K 0) (unitProbe K π) (fun _ => (profile_unit _).1)
    (fun _ => (profile_unit _).1),Complex.ofReal_re]
  simp only [localRatio,localDensity,piece_matches]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.raw_sub
#print axioms XuGap.MagneticGrid.test_positive
#print axioms XuGap.MagneticGrid.test_mono
#print axioms XuGap.MagneticGrid.actual_test
