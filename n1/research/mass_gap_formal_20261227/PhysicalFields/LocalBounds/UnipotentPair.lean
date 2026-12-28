import LocalBounds.FlipOrbit
/-! The two complex unipotent subgroups generate all of SL(2,ℂ).
On the open cell three factors suffice. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

theorem Compose.curve_e_add (u v : ℂ) : curveE (u+v) = curveE u * curveE v := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [curveE,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem Compose.curve_f_add (u v : ℂ) : curveF (u+v) = curveF u * curveF v := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [curveF,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem Compose.curve_e_image (u : ℂ) (z : Z) :
    dottedImage (curveE u) z = (z.1 + conj u * z.2,z.2) := by
  simp [curveE,dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def]

theorem Compose.curve_f_image (u : ℂ) (z : Z) :
    dottedImage (curveF u) z = (z.1,z.2 + conj u * z.1) := by
  simp [curveF,dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,add_comm]

theorem Compose.three_unipotents (g : SL2) (ne : (g:Mat2) 1 0 ≠ 0) :
    g = curveE (((g:Mat2) 0 0 - 1)/(g:Mat2) 1 0) * curveF ((g:Mat2) 1 0) *
      curveE (((g:Mat2) 1 1 - 1)/(g:Mat2) 1 0) := by
  have det := g.property
  rw [Matrix.det_fin_two] at det
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [curveE,curveF,Matrix.mul_apply,Fin.sum_univ_two,ne]
  all_goals field_simp
  all_goals first | ring1 | linear_combination -det

theorem Compose.unipotent_generation (good : SL2 → Prop)
    (comp : ∀ g h, good g → good h → good (g*h)) (upper : ∀ u, good (curveE u))
    (lower : ∀ u, good (curveF u)) (g : SL2) : good g := by
  have cell (k : SL2) (ne : (k:Mat2) 1 0 ≠ 0) : good k := by
    rw [three_unipotents k ne]
    exact comp _ _ (comp _ _ (upper _) (lower _)) (upper _)
  by_cases ne : (g:Mat2) 1 0 ≠ 0
  · exact cell g ne
  have z := not_ne_iff.mp ne
  have a : (g:Mat2) 0 0 ≠ 0 := by
    intro h
    have d := g.property
    rw [Matrix.det_fin_two] at d
    simp [h,z] at d
  have c : ((curveF 1 * g:SL2):Mat2) 1 0 ≠ 0 := by
    simp [curveF,Matrix.mul_apply,Fin.sum_univ_two,z,a]
  have key := comp _ _ (lower (-1)) (cell _ c)
  rwa [← mul_assoc,← curve_f_add,neg_add_cancel,curve_f_tangent.1,one_mul] at key

theorem Compose.unipotent_pair (f : Z → V)
    (upper : ∀ u z, A (curveE u) (f z) = f (dottedImage (curveE u) z))
    (lower : ∀ u z, A (curveF u) (f z) = f (dottedImage (curveF u) z))
    (r : SL2) (z : Z) : A r (f z) = f (dottedImage r z) := by
  refine unipotent_generation (fun r => ∀ z, A r (f z) = f (dottedImage r z))
    ?_ upper lower r z
  intro g h i j w
  rw [map_mul,LinearEquiv.mul_apply,j,i,dotted_product]

#print axioms XuGap.Compose.curve_e_add
#print axioms XuGap.Compose.curve_f_add
#print axioms XuGap.Compose.curve_e_image
#print axioms XuGap.Compose.curve_f_image
#print axioms XuGap.Compose.three_unipotents
#print axioms XuGap.Compose.unipotent_generation
#print axioms XuGap.Compose.unipotent_pair
end XuGap
