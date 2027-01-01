import ExactContacts.TraceOutside
import ExactContacts.BaseComparison

/-!
# The original tail before division by the vacuum
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def tailDensity (β r : ℝ) (U : Config n) :=
  ∑ x : Site n, ∑ y : Site n, if r ≤ radius x y then (edgeDensity β x y U).re else 0

variable (b : Geometry) (β r : ℝ)

theorem edge_native (x y : Site b.n) (a : x ≠ y) (U : Config b.n) :
    (edgeDensity β x y U).re = twistedGauge β U * XuGap.MagneticGrid.siteWeight U x y := by
  by_cases h : twistedGauge β U = 0
  · simp [edgeDensity,← gauge_eq,h]
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  simp only [edgeDensity,edgeWord,if_neg a,map_sum,← gauge_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum,XuGap.MagneticGrid.siteWeight,native_entry b h]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  rw [spectral_pair b e (fun d => a (congrArg Prod.fst d)),Complex.ofReal_re]

theorem tail_integrable : Integrable (tailDensity β r) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => ?_
  split
  · exact (Complex.continuous_re.comp (edge_continuous β x y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integrable_zero _ _ _

theorem tail_value :
    (∫ U, tailDensity β r U ∂linkMeasure b.n) = undividedTail (n:=b.n) β r := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  have a (x y : Site b.n) : Integrable
      (fun U => if r ≤ radius x y then (edgeDensity β x y U).re else 0) (linkMeasure b.n) := by
    by_cases h : r ≤ radius x y
    · simp only [if_pos h]
      exact (Complex.continuous_re.comp (edge_continuous β x y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [if_neg h]
    exact integrable_zero _ _ _
  unfold tailDensity undividedTail
  rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => a x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum _ (fun y _ => a x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : r ≤ radius x y <;> simp only [h,if_true,if_false,integral_zero,edge]

end ExactContacts.Marked
