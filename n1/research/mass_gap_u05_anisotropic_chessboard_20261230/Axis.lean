import LatticeDag.Seam

/-! Oriented translations of ordered words. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
def axis (μ : Fin 4) (t : ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => if ν = μ then t else 0

theorem component (μ ν : Fin 4) (t : ℝ) :
    axis μ t ν = if ν = μ then t else 0 := rfl

theorem axis_add (μ : Fin 4) (a b : ℝ) :
    axis μ (a+b) = axis μ a + axis μ b := by
  ext ν
  simp only [component, PiLp.add_apply]
  split <;> simp

theorem axis_neg (μ : Fin 4) (a : ℝ) : axis μ (-a) = -axis μ a := by
  ext ν
  simp only [component, PiLp.neg_apply]
  split <;> simp

theorem axis_flip (μ : Fin 4) (t : ℝ) : BoundsSplit.flip μ (axis μ t) = -axis μ t := by
  ext ν
  simp only [flip_apply, component, PiLp.neg_apply]
  split <;> simp

def slide (μ : Fin 4) (t : ℝ) (w : Word) : Word := w.map (shiftM (axis μ t))

theorem slide_append (μ : Fin 4) (t : ℝ) (u v : Word) :
    slide μ t (u ++ v) = slide μ t u ++ slide μ t v := List.map_append

theorem slide_zero (μ : Fin 4) (w : Word) : slide μ 0 w = w := by
  unfold slide
  refine Eq.trans ?_ (List.map_id w)
  refine List.map_congr_left fun p _ => ?_
  refine Prod.ext rfl ?_
  ext x
  change p.2 (x - axis μ 0) = p.2 x
  have e : axis μ 0 = 0 := by ext; simp [component]
  rw [e,sub_zero]

theorem slide_twice (μ : Fin 4) (a b : ℝ) (w : Word) :
    slide μ a (slide μ b w) = slide μ (a+b) w := by
  unfold slide
  rw [List.map_map]
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  ext x
  change p.2 (x - axis μ a - axis μ b) = p.2 (x - axis μ (a+b))
  rw [axis_add,sub_sub]

theorem reflect_slide (θ : Fin 4 → Label → Label) (μ : Fin 4) (a : ℝ) (w : Word) :
    reflW θ μ (slide μ a w) = slide μ (-a) (reflW θ μ w) := by
  unfold slide reflW
  rw [List.map_reverse,List.map_map,List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun p _ => Prod.ext rfl ?_)
  ext x
  change conj (p.2 (BoundsSplit.flip μ x - axis μ a)) = conj (p.2 (BoundsSplit.flip μ (x - axis μ (-a))))
  rw [map_sub (BoundsSplit.flip μ),axis_flip,axis_neg,neg_neg]

def reflected (θ : Fin 4 → Label → Label) (μ : Fin 4) (ℓ : ℝ) (w : Word) :=
  slide μ ℓ (reflW θ μ w)

theorem reflected_twice {θ : Fin 4 → Label → Label}
    (h : ∀ p ∈ w, θ μ (θ μ p.1) = p.1) (ℓ : ℝ) :
    reflected θ μ ℓ (reflected θ μ ℓ w) = w := by
  unfold reflected
  rw [reflect_slide,reflW_reflW h,slide_twice,add_neg_cancel,slide_zero]

#print axioms StripBound.axis
#print axioms StripBound.component
#print axioms StripBound.axis_add
#print axioms StripBound.axis_neg
#print axioms StripBound.axis_flip
#print axioms StripBound.slide
#print axioms StripBound.slide_append
#print axioms StripBound.slide_zero
#print axioms StripBound.slide_twice
#print axioms StripBound.reflect_slide
#print axioms StripBound.reflected
#print axioms StripBound.reflected_twice

end StripBound
end
