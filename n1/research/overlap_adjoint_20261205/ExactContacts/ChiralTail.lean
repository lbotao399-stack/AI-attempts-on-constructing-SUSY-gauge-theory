import ExactContacts.ChiralColumns

/-!
# Determinant weights at positive base-period separation
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def tailMask (n : ℕ) [NeZero n] (r : ℝ) (p q : Point n) : ℝ :=
  if r ≤ radius p.1 q.1 then 1 else 0

def chiralTail (n : ℕ) [NeZero n] (β r : ℝ) :=
  chiralIntegral β (tailMask n r)

variable (b : Geometry) (β : ℝ) {r : ℝ}

theorem tail_marked (t : 0 < r) (U : Config b.n) :
    tailDensity β r U = pairedColumn β (tailMask b.n r) U := by
  simp only [pairedColumn,Point,Fintype.sum_prod_type (α₁:=Site b.n) (α₂:=Fin 3),tailDensity]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (γ:=Fin 3)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : r ≤ radius x y
  · have e : x ≠ y := fun q => (not_le.mpr t) (by simpa [q,radius_zero] using h)
    rw [if_pos h,edge_native b β _ _ e]
    simp only [tailMask,if_pos h,linkEntry,one_mul,XuGap.MagneticGrid.siteWeight,Finset.mul_sum]
  simp [h,tailMask]

theorem tail_bracket (t : 0 < r) :
    Bracket (chiralTail b.n β r) (undividedTail (n:=b.n) β r) := by
  rw [← tail_value b,funext (tail_marked b β t)]
  exact chiral_price β b _ fun _ _ => by unfold tailMask; split <;> norm_num

end ExactContacts.Marked
