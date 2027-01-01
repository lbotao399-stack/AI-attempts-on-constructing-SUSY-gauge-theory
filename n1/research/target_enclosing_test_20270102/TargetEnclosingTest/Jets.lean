import TargetEnclosingTest.Ward

/-! Ordered derivatives keep the enclosing support and commute with the required finite operations. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def jet : List I4 → Tst → Tst
  | [], f => f
  | j :: t, f => d j (jet t f)

theorem derivative_support (i : I4) (f : Tst) : tsupport (d i f) ⊆ tsupport f := by
  intro x
  contrapose!
  simp only [notMem_tsupport_iff_eventuallyEq]
  intro l
  have t := d_germ i (f := f) (g := 0) l
  rwa [map_zero] at t

theorem jet_support (t : List I4) (f : Tst) : tsupport (jet t f) ⊆ tsupport f := by
  induction t with
  | nil => exact Set.Subset.rfl
  | cons j t ih => exact (derivative_support j _).trans ih

def Scaled (r : ℝ) (b : ℂ) (f g : Tst) : Prop := ∀ y : E4, f y = b * g (r⁻¹ • y)

variable {r : ℝ} {b : ℂ} {f g u v : Tst}

theorem Scaled.sub (h : Scaled r b f g) (l : Scaled r b u v) :
    Scaled r b (f-u) (g-v) := by
  intro y
  change f y - u y = b * (g (r⁻¹ • y) - v (r⁻¹ • y))
  rw [h,l,mul_sub]

theorem Scaled.add (h : Scaled r b f g) (l : Scaled r b u v) :
    Scaled r b (f+u) (g+v) := by
  intro y
  change f y + u y = b * (g (r⁻¹ • y) + v (r⁻¹ • y))
  rw [h,l,mul_add]

theorem Scaled.times (c : ℂ) (h : Scaled r b f g) : Scaled r b (c • f) (c • g) := by
  intro y
  change c * f y = b * (c * g (r⁻¹ • y))
  rw [h,mul_left_comm]

theorem scaled_sum {F G : I4 → Tst} (h : ∀ i, Scaled r b (F i) (G i)) :
    Scaled r b (∑ i, F i) (∑ i, G i) := by
  intro y
  rw [sum_apply,sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i y

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.jet
#print axioms TargetEnclosingTest.derivative_support
#print axioms TargetEnclosingTest.jet_support
#print axioms TargetEnclosingTest.Scaled
#print axioms TargetEnclosingTest.Scaled.sub
#print axioms TargetEnclosingTest.Scaled.add
#print axioms TargetEnclosingTest.Scaled.times
#print axioms TargetEnclosingTest.scaled_sum
