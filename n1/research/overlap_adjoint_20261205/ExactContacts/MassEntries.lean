import ExactContacts.MassReading
import ExactContacts.ProbePrice

/-!
# The marked density under the ordinary positive mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def massiveEntry (β m : ℝ) (p q : Point n) (U : Config n) :=
  if p = q then 0 else twistedGauge β U *
    magnitude (switched (deformed (Magnetic.overlap U) m) (rowSet (doubleRows p q)))

variable (b : Geometry) (β m : ℝ) (p q : Point b.n) (U : Config b.n)

theorem massiveEntry_nonneg : 0 ≤ massiveEntry β m p q U := by
  unfold massiveEntry
  split
  · exact le_rfl
  exact mul_nonneg (gauge_positive _ _) (Real.sqrt_nonneg _)

theorem massiveEntry_cont :
    Continuous (massiveEntry β m p q) := by
  by_cases e : p = q
  · rw [show massiveEntry β m p q = fun _ => 0 from funext fun _ => if_pos e]
    exact continuous_const
  let A (V : Config b.n) := -charge * LatticeDag.Periodic.extension V m
  have t : Continuous A := continuous_const.mul (LatticeDag.Periodic.extension_continuous m)
  refine ((LatticeDag.Periodic.gaugeDensity_continuous β).mul
    ((switched_continuous (rowSet (doubleRows p q))).comp t)).congr fun V => ?_
  rw [massiveEntry,if_neg e,gauge_eq]
  by_cases a : Magnetic.gaugeDensity β V = 0
  · rw [a,zero_mul,zero_mul]
  have h : A V = deformed (Magnetic.overlap V) m := by
    unfold A
    rw [LatticeDag.Periodic.extension_eq a,Magnetic.majorana,←deform_eq,←mul_assoc,
      charge_inverse,one_mul]
  rw [Function.comp_apply,h]

theorem entry_zero : massiveEntry β 0 p q U = linkEntry β p q U := by
  by_cases h : twistedGauge β U = 0
  · simp [massiveEntry,linkEntry,h]
  have a : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  rw [linkEntry,native_entry b h,massiveEntry,deformed_zero]
  split
  next d => rw [d,two_same (magnetic_reachable a),mul_zero]
  next d => rw [singular_reading b a d]

variable {m}

theorem entry_error (a : 0 ≤ β) (u : 0 ≤ m) (v : m ≤ 1) :
    |massiveEntry β m p q U - linkEntry β p q U| ≤
      Real.exp β^(6*b.n^4) * Real.sqrt (Fintype.card (Slot b.n) * m) := by
  rw [←entry_zero b β p q U,massiveEntry,massiveEntry,deformed_zero]
  by_cases h : twistedGauge β U = 0
  · simp only [h,zero_mul,ite_self,sub_self,abs_zero]; positivity
  split
  · rw [sub_self,abs_zero]; positivity
  have t := magnetic_reachable ((gauge_eq β U) ▸ h)
  rw [←mul_sub,abs_mul,abs_of_nonneg (gauge_positive _ _)]
  exact mul_le_mul (gauge_ceiling β a U) (switched_price t.cross _ u v) (abs_nonneg _) (by positivity)

end ExactContacts.Marked
