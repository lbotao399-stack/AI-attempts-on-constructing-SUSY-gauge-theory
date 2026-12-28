import LocalBounds.RightGenerators
/-! The right infinitesimal action satisfies the three sl₂ brackets.
We differentiate identities on the actual field orbits. -/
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

variable (poly : tensorOrbits A)

theorem Compose.change_product {f : ℂ → ℂ} {g : ℂ → V} {a b : ℂ}
    (hf : complexJet f a b) (hg : dottedChange g y) :
    dottedChange (fun u => f u • g u) (b • g 0 + f 0 • y) := by
  intro l
  obtain ⟨c,hc⟩ := hg l
  simp only [map_add,map_smul,smul_eq_mul]
  exact ⟨_,jet_mul hf hc⟩

theorem Compose.generator_change (h : dottedTangent P X) (x : V) :
    dottedChange (fun u => A (P u) x) (dottedGenerator poly h x) :=
  orbit_change poly h x

theorem Compose.bracket_he (x : V) :
    rightH poly (rightE poly x) = rightE poly (rightH poly x) + (2:ℂ) • rightE poly x := by
  have law (u : ℂ) : A (curveE u) (rightH poly x) =
      rightH poly (A (curveE u) x) + (-2 * conj u) • rightE poly (A (curveE u) x) := by
    rw [rotate_h poly]
    simp [dottedMatrix,curveE]
  have h := generator_change poly curve_e_tangent (rightH poly x)
  simp only [law] at h
  have d := generator_change poly curve_e_tangent x
  have e := change_add (change_map d (rightH poly))
    (change_product (jet_const_mul (-2) (jet_star jet_id)) (change_map d (rightE poly)))
  simp only [curve_e_tangent.1,map_one,mul_one,map_zero,mul_zero,
    zero_smul,add_zero] at e
  have k : rightE poly (rightH poly x) = rightH poly (rightE poly x) +
      (-2:ℂ) • rightE poly x := change_unique h e
  rw [k]
  module

theorem Compose.bracket_hf (x : V) :
    rightH poly (rightF poly x) = rightF poly (rightH poly x) + (-2:ℂ) • rightF poly x := by
  have law (u : ℂ) : A (curveF u) (rightH poly x) =
      rightH poly (A (curveF u) x) + (2 * conj u) • rightF poly (A (curveF u) x) := by
    rw [rotate_h poly]
    simp [dottedMatrix,curveF]
  have h := generator_change poly curve_f_tangent (rightH poly x)
  simp only [law] at h
  have d := generator_change poly curve_f_tangent x
  have e := change_add (change_map d (rightH poly))
    (change_product (jet_const_mul 2 (jet_star jet_id)) (change_map d (rightF poly)))
  simp only [curve_f_tangent.1,map_one,mul_one,map_zero,mul_zero,
    zero_smul,add_zero] at e
  have k : rightF poly (rightH poly x) = rightH poly (rightF poly x) +
      (2:ℂ) • rightF poly x := change_unique h e
  rw [k]
  module

theorem Compose.bracket_ef (x : V) :
    rightE poly (rightF poly x) = rightH poly x + rightF poly (rightE poly x) := by
  have law (u : ℂ) : A (curveE u) (rightF poly x) =
      conj u • rightH poly (A (curveE u) x) +
      (-(1:ℂ) * (conj u * conj u)) • rightE poly (A (curveE u) x) +
      rightF poly (A (curveE u) x) := by
    rw [rotate_f poly]
    simp [dottedMatrix,curveE,sq]
  have h := generator_change poly curve_e_tangent (rightF poly x)
  simp only [law] at h
  have d := generator_change poly curve_e_tangent x
  have j := jet_star jet_id
  have e := change_add (change_add (change_product j (change_map d (rightH poly)))
    (change_product (jet_const_mul (-1) (jet_mul j j)) (change_map d (rightE poly))))
    (change_map d (rightF poly))
  simp only [curve_e_tangent.1,map_one,one_smul,map_zero,mul_zero,
    zero_mul,zero_smul,add_zero] at e
  exact change_unique h e

#print axioms XuGap.Compose.change_product
#print axioms XuGap.Compose.generator_change
#print axioms XuGap.Compose.bracket_he
#print axioms XuGap.Compose.bracket_hf
#print axioms XuGap.Compose.bracket_ef
end XuGap
