import SampleGeometry

/-! Actual no-wrap covariance for every integer 4D displacement. The
intermediate path stays in the coordinate rectangle between the endpoints:
all translated supports lie in the same convex lifted physical box. Negative
moves use the proved positive unit move in reverse. Integer composition is not
based on an unsupported assumption that endpoint shifts alone have no AP sign. -/
set_option autoImplicit false
noncomputable section
open Paper Step17Prep Step17Prep.Finite Step18.Canonical
open scoped Topology SchwartzMap
namespace Step17Prep.NoWrap

variable {N : ℕ+} {k : ℕ}

theorem tsupport_translateTest (v : Paper.Space) (f : JointTest k) :
    tsupport (translateTest v f) = (fun x : Configuration k => x-(fun _ => v)) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage (f : Configuration k → ℂ) (Homeomorph.subRight (fun _ : Fin k => v))

/-- The strict physical box is coordinate-convex. If the two endpoint profiles
fit, every componentwise interpolating translate fits as well. -/
theorem fits_intermediate (a : ℝ) (f : JointTest k) (v w : Paper.Space)
    (hf : Fits N a f) (hv : Fits N a (translateTest v f))
    (hbetween : ∀ μ, min 0 (v μ) ≤ w μ ∧ w μ ≤ max 0 (v μ)) :
    Fits N a (translateTest w f) := by
  intro x hx j μ
  rw [tsupport_translateTest] at hx
  let y : Configuration k := x-(fun _ => w)
  have hy : y ∈ tsupport f := hx
  have hyv : (y+(fun _ => v)) ∈ tsupport (translateTest v f) := by
    rw [tsupport_translateTest]
    change y+(fun _ : Fin k => v)-(fun _ : Fin k => v) ∈ tsupport f
    rw [add_sub_cancel_right]
    exact hy
  obtain ⟨h₁,h₂⟩ := hf y hy j μ
  obtain ⟨h₃,h₄⟩ := hv _ hyv j μ
  change -a*(N.val:ℝ) < 2*(x j μ-w μ) at h₁
  change 2*(x j μ-w μ) < a*(N.val:ℝ) at h₂
  change -a*(N.val:ℝ) < 2*(x j μ-w μ+v μ) at h₃
  change 2*(x j μ-w μ+v μ) < a*(N.val:ℝ) at h₄
  have hw := hbetween μ
  by_cases hvμ : 0 ≤ v μ
  · rw [min_eq_left hvμ, max_eq_right hvμ] at hw
    exact ⟨by linarith [hw.1,hw.2],by linarith [hw.1,hw.2]⟩
  · have hv' := le_of_not_ge hvμ
    rw [min_eq_right hv', max_eq_left hv'] at hw
    exact ⟨by linarith [hw.1,hw.2],by linarith [hw.1,hw.2]⟩

@[simp] theorem meshVector_zero (a : ℝ) : meshVector a 0 = 0 := by
  ext μ
  simp

theorem meshVector_add (a : ℝ) (d e : Fin 4 → ℤ) : meshVector a (d+e) = meshVector a d + meshVector a e := by
  ext μ
  change a*((d μ + e μ : ℤ):ℝ) = a*(d μ:ℝ)+a*(e μ:ℝ)
  rw [Int.cast_add,mul_add]

/-- The translation action on the actual joint test under integer displacements. -/
theorem meshTranslate_add (a : ℝ) (d e : Fin 4 → ℤ) (f : JointTest k) :
    translateTest (meshVector a d) (translateTest (meshVector a e) f) =
      translateTest (meshVector a (d+e)) f := by
  rw [translateTest_add,meshVector_add]

def Partial (d z : Fin 4 → ℤ) : Prop := ∀ μ, min 0 (d μ) ≤ z μ ∧ z μ ≤ max 0 (d μ)

theorem partial_self (d : Fin 4 → ℤ) : Partial d d := fun _ => ⟨min_le_right _ _,le_max_right _ _⟩

theorem partial_real (a : ℝ) (ha : 0 < a) (d z : Fin 4 → ℤ) (h : Partial d z) :
    ∀ μ, min 0 (meshVector a d μ) ≤ meshVector a z μ ∧ meshVector a z μ ≤ max 0 (meshVector a d μ) := by
  intro μ
  obtain ⟨h₁,h₂⟩ := h μ
  by_cases hp : 0 ≤ d μ
  · rw [min_eq_left hp] at h₁
    rw [max_eq_right hp] at h₂
    have hd : 0 ≤ a*(d μ:ℝ) := mul_nonneg ha.le (by exact_mod_cast hp)
    change min 0 (a*(d μ:ℝ)) ≤ a*(z μ:ℝ) ∧ a*(z μ:ℝ) ≤ max 0 (a*(d μ:ℝ))
    rw [min_eq_left hd,max_eq_right hd]
    exact ⟨mul_nonneg ha.le (by exact_mod_cast h₁),mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) ha.le⟩
  · have hp' := le_of_not_ge hp
    rw [min_eq_right hp'] at h₁
    rw [max_eq_left hp'] at h₂
    have hd : a*(d μ:ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by exact_mod_cast hp')
    change min 0 (a*(d μ:ℝ)) ≤ a*(z μ:ℝ) ∧ a*(z μ:ℝ) ≤ max 0 (a*(d μ:ℝ))
    rw [min_eq_right hd,max_eq_left hd]
    exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) ha.le,mul_nonpos_of_nonneg_of_nonpos ha.le (by exact_mod_cast h₂)⟩

/-- Move one coordinate toward zero and stay in the componentwise rectangle. -/
theorem partial_towards_pos {d z : Fin 4 → ℤ} (h : Partial d z) (μ : Fin 4) (hp : 0 < z μ) :
    Partial d (z-intUnit μ) := by
  intro i
  obtain ⟨hl,hu⟩ := h i
  by_cases hi : i=μ
  · subst i
    simp only [Pi.sub_apply,intUnit,Pi.single_eq_same]
    exact ⟨by have := min_le_left (0:ℤ) (d μ); omega,by omega⟩
  · simpa [intUnit,hi] using h i

theorem partial_towards_neg {d z : Fin 4 → ℤ} (h : Partial d z) (μ : Fin 4) (hp : z μ < 0) :
    Partial d (z+intUnit μ) := by
  intro i
  obtain ⟨hl,hu⟩ := h i
  by_cases hi : i=μ
  · subst i
    simp only [Pi.add_apply,intUnit,Pi.single_eq_same]
    exact ⟨by omega,by have := le_max_left (0:ℤ) (d μ); omega⟩
  · simpa [intUnit,hi] using h i

/-- Natural well-founded path length on four integer coordinates. -/
def pathWeight (z : Fin 4 → ℤ) : ℕ := ∑ μ, (z μ).natAbs

private theorem natAbs_sub_one_lt (z : ℤ) (hz : 0<z) : (z-1).natAbs < z.natAbs := by
  have h₁ := Int.natAbs_of_nonneg (show 0≤z-1 by omega)
  have h₂ := Int.natAbs_of_nonneg hz.le
  omega

private theorem natAbs_add_one_lt (z : ℤ) (hz : z<0) : (z+1).natAbs < z.natAbs := by
  have h := natAbs_sub_one_lt (-z) (by omega)
  rw [show -z-1 = -(z+1) by ring, Int.natAbs_neg,Int.natAbs_neg] at h
  exact h

theorem pathWeight_pos_decrease (z : Fin 4 → ℤ) (μ : Fin 4) (h : 0 < z μ) :
    pathWeight (z-intUnit μ) < pathWeight z := by
  classical
  unfold pathWeight
  rw [← Finset.sum_erase_add _ (fun i => ((z-intUnit μ) i).natAbs) (Finset.mem_univ μ),
    ← Finset.sum_erase_add _ (fun i => (z i).natAbs) (Finset.mem_univ μ)]
  have he : (∑ i ∈ Finset.univ.erase μ, ((z-intUnit μ) i).natAbs) =
      ∑ i ∈ Finset.univ.erase μ, (z i).natAbs := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [intUnit,(Finset.mem_erase.mp hi).1]
  rw [he]
  apply Nat.add_lt_add_left
  simpa [intUnit] using natAbs_sub_one_lt (z μ) h

theorem pathWeight_neg_decrease (z : Fin 4 → ℤ) (μ : Fin 4) (h : z μ < 0) :
    pathWeight (z+intUnit μ) < pathWeight z := by
  classical
  unfold pathWeight
  rw [← Finset.sum_erase_add _ (fun i => ((z+intUnit μ) i).natAbs) (Finset.mem_univ μ),
    ← Finset.sum_erase_add _ (fun i => (z i).natAbs) (Finset.mem_univ μ)]
  have he : (∑ i ∈ Finset.univ.erase μ, ((z+intUnit μ) i).natAbs) =
      ∑ i ∈ Finset.univ.erase μ, (z i).natAbs := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [intUnit,(Finset.mem_erase.mp hi).1]
  rw [he]
  apply Nat.add_lt_add_left
  simpa [intUnit] using natAbs_add_one_lt (z μ) h

/-- Monotone axis path from 0 to any integer displacement. This finite
composition theorem is specialized below to the literal Target correlation. -/
private theorem all_mesh_of_unit (a : ℝ) (ha : 0<a) (K : JointTest k → ℂ)
    (hunit : ∀ μ (g : JointTest k), Fits N a g → Fits N a (translateTest (meshVector a (intUnit μ)) g) →
      K (translateTest (meshVector a (intUnit μ)) g) = K g)
    (f : JointTest k) (d : Fin 4 → ℤ) (hf : Fits N a f)
    (hd : Fits N a (translateTest (meshVector a d) f)) :
    K (translateTest (meshVector a d) f) = K f := by
  have hfits (z : Fin 4 → ℤ) (h : Partial d z) : Fits N a (translateTest (meshVector a z) f) :=
    fits_intermediate a f (meshVector a d) (meshVector a z) hf hd (partial_real a ha d z h)
  have main (n : ℕ) : ∀ z : Fin 4 → ℤ, pathWeight z = n → Partial d z →
      K (translateTest (meshVector a z) f) = K f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hw hp
      by_cases hz : z=0
      · subst z; simp
      · have hn : ∃ μ, z μ ≠ 0 := by
          by_contra h
          push Not at h
          apply hz
          funext μ
          exact h μ
        obtain ⟨μ,hμ⟩ := hn
        rcases lt_or_gt_of_ne hμ with hneg|hpos
        · let z' := z+intUnit μ
          have hp' : Partial d z' := partial_towards_neg hp μ hneg
          have hw' : pathWeight z' < n := hw ▸ pathWeight_neg_decrease z μ hneg
          have he : translateTest (meshVector a (intUnit μ)) (translateTest (meshVector a z) f) =
              translateTest (meshVector a z') f := by rw [meshTranslate_add,add_comm]
          have hcmp := hunit μ (translateTest (meshVector a z) f) (hfits z hp) (he ▸ hfits z' hp')
          rw [he] at hcmp
          exact hcmp.symm.trans (ih (pathWeight z') hw' z' rfl hp')
        · let z' := z-intUnit μ
          have hp' : Partial d z' := partial_towards_pos hp μ hpos
          have hw' : pathWeight z' < n := hw ▸ pathWeight_pos_decrease z μ hpos
          have he : translateTest (meshVector a (intUnit μ)) (translateTest (meshVector a z') f) =
              translateTest (meshVector a z) f := by rw [meshTranslate_add,add_comm]; dsimp [z']; rw [sub_add_cancel]
          have hcmp := hunit μ (translateTest (meshVector a z') f) (hfits z' hp') (he ▸ hfits z hp)
          rw [he] at hcmp
          exact hcmp.trans (ih (pathWeight z') hw' z' rfl hp')
  exact main (pathWeight d) d rfl (partial_self d)

/-- Arbitrary integer lattice displacements (positive and negative, all four
coordinates, any word length), on the actual no-wrap support domain. This
is not only a unit or single-axis theorem. -/
theorem latticeCorrelation_mesh_noWrap (a β : ℝ) (ha : 0<a) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    (l : Fin k → Paper.Field) (f : JointTest k) (d : Fin 4 → ℤ)
    (hf : Fits N a f) (hd : Fits N a (translateTest (meshVector a d) f)) :
    latticeCorrelation (N := N) a β c Z l (translateTest (meshVector a d) f) =
      latticeCorrelation (N := N) a β c Z l f :=
  all_mesh_of_unit a ha (fun g => latticeCorrelation (N := N) a β c Z l g)
    (fun μ g hg hg' => latticeCorrelation_unit_noWrap a β ha c μ Z hZ l g hg hg') f d hf hd

#print axioms fits_intermediate
#print axioms meshVector_add
#print axioms partial_real
#print axioms partial_towards_pos
#print axioms partial_towards_neg
#print axioms pathWeight_pos_decrease
#print axioms pathWeight_neg_decrease
#print axioms latticeCorrelation_mesh_noWrap
end Step17Prep.NoWrap
