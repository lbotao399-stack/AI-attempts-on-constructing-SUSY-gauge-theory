import CoeffLinearity
import CanonicalConnectedLimit
import SchwartzTranslationContinuity

/-! The actual finite-order unweighted one-position C^m jet norm. Its
translation estimates concern genuine Paper.Space profiles, not a modulus
postulated for source coefficients. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Exponent Step17Prep.Log
open scoped SchwartzMap Topology BigOperators ContDiff Pointwise

/-- Maximum of the global suprema of all derivative operator norms through
order m (an unweighted Schwartz seminorm family). -/
def jet (m : ℕ) : Seminorm ℂ (JointTest 1) :=
  (Finset.range (m+1)).sup (SchwartzMap.seminorm ℂ 0)

theorem jet_deriv_le (m n : ℕ) (hn : n≤m) (f : JointTest 1) (x : Configuration 1) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ jet m f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n x).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

/-- Every directional mixed derivative along unit directions is bounded by
the same seminorm; hence this norm dominates the usual coordinate C^m norm. -/
theorem jet_directional_deriv_le (m n : ℕ) (hn : n≤m) (f : JointTest 1)
    (x : Configuration 1) (v : Fin n → Configuration 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n f x v‖ ≤ jet m f := by
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f x‖ * ∏ j, ‖v j‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ n f x‖ * 1 := by
      gcongr
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hv j)
    _ ≤ jet m f := by rw [mul_one]; exact jet_deriv_le m n hn f x

/-- Translation preserves all unweighted derivative seminorms in the sense
needed for the physical fixed-box bound. -/
theorem jet_translate_le (m : ℕ) (v : Paper.Space) (f : JointTest 1) :
    jet m (translateTest v f) ≤ jet m f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro n hn
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _)
  intro x
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ n (fun z : Configuration 1 => f (z-(fun _ => v))) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact jet_deriv_le m n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) f _

theorem jet_translate (m : ℕ) (v : Paper.Space) (f : JointTest 1) :
    jet m (translateTest v f) = jet m f := by
  apply le_antisymm (jet_translate_le m v f)
  have h := jet_translate_le m (-v) (translateTest v f)
  simpa only [translateTest_add,neg_add_cancel,translateTest_zero] using h

/-- One extra derivative gives the global mean-value estimate for the
difference of two translates, in exactly the same unweighted seminorm. -/
theorem jet_translate_sub_le (m : ℕ) (v z : Paper.Space) (f : JointTest 1) :
    jet m (translateTest v f - translateTest z f) ≤
      jet (m+1) f * ‖v-z‖ := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (apply_nonneg _ _) (norm_nonneg _))
  intro n hn
  apply SchwartzMap.seminorm_le_bound _ _ _ _
    (mul_nonneg (apply_nonneg _ _) (norm_nonneg _))
  intro x
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ n ((fun y : Configuration 1 => f (y-(fun _ => v))) -
      (fun y : Configuration 1 => f (y-(fun _ => z)))) x‖ ≤ _
  have hf : ContDiff ℝ (n : ℕ∞) (fun y : Configuration 1 => f (y-(fun _ => v))) :=
    (translateTest v f).smooth n
  have hg : ContDiff ℝ (n : ℕ∞) (fun y : Configuration 1 => f (y-(fun _ => z))) :=
    (translateTest z f).smooth n
  rw [iteratedFDeriv_sub hf hg,Pi.sub_apply,iteratedFDeriv_comp_sub,iteratedFDeriv_comp_sub]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
  have hb (y : Configuration 1) (_ : y∈Set.univ) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ jet (m+1) f := by
    rw [norm_fderiv_iteratedFDeriv]
    exact jet_deriv_le (m+1) (n+1) (by have := Finset.mem_range.mp hn; omega) f y
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) hb (convex_univ : Convex ℝ (Set.univ : Set (Configuration 1)))
    (Set.mem_univ (x-(fun _ => z))) (Set.mem_univ (x-(fun _ => v)))
  have he : (x-(fun _ : Fin 1 => v))-(x-(fun _ : Fin 1 => z)) = fun _ => -(v-z) := by
    funext j
    change (x j-v)-(x j-z) = -(v-z)
    abel
  rw [he,pi_norm_const, norm_neg] at hh
  exact hh

/-- Common translated support set of one profile, built from the fixed
original compact support and the ACTUAL closed physical translation cell. -/
def displacement (x : Coordinates) : Configuration 1 := fun _ => WithLp.toLp 2 x

theorem displacement_continuous : Continuous displacement :=
  continuous_pi fun _ => PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)

def enlargedSupport (a0 : ℝ) (f : JointTest 1) : Set (Configuration 1) :=
  tsupport f + displacement '' cell a0

theorem enlargedSupport_compact (a0 : ℝ) (f : JointTest 1)
    (hf : HasCompactSupport (f : Configuration 1 → ℂ)) : IsCompact (enlargedSupport a0 f) :=
  (show IsCompact (tsupport f) from hf).add ((cell_compact a0).image displacement_continuous)

theorem translate_support_subset (a0 : ℝ) (f : JointTest 1) (x : Coordinates)
    (hx : x∈cell a0) :
    tsupport (translateTest (WithLp.toLp 2 x) f) ⊆ enlargedSupport a0 f := by
  intro y hy
  have hpre := tsupport_comp_subset_preimage
    (f := fun t : Configuration 1 => t-displacement x) (g := (f : Configuration 1 → ℂ))
    (continuous_id.sub continuous_const)
  have hp : y-displacement x∈tsupport f := hpre hy
  change y ∈ tsupport f + displacement '' cell a0
  exact ⟨y-displacement x,hp,displacement x,⟨x,hx,rfl⟩,sub_add_cancel y _⟩

/-- Both translated profiles and their difference stay in the SAME enlarged
support. Thus telescoping can use a single coherent local source estimate. -/
theorem diff_support_subset {K : Set (Configuration 1)} (f g : JointTest 1)
    (hf : tsupport f⊆K) (hg : tsupport g⊆K) : tsupport (f-g)⊆K :=
  (tsupport_sub (f : Configuration 1 → ℂ) (g : Configuration 1 → ℂ)).trans
    (Set.union_subset hf hg)

#print axioms jet_deriv_le
#print axioms jet_directional_deriv_le
#print axioms jet_translate
#print axioms jet_translate_sub_le
#print axioms enlargedSupport_compact
#print axioms translate_support_subset
#print axioms diff_support_subset
end Step17Prep.Jet
