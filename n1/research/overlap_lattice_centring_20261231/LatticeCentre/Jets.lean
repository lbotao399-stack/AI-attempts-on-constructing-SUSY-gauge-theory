import Board.Split

/-! A finite-dimensional target for the derivatives of a bounded family of
tests. The norm is the actual operator norm of each multilinear derivative. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

abbrev Jet (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) ℂ

/-- Coordinates on a basis of the actual four-space determine each derivative. -/
theorem jet_finite (j : ℕ) : FiniteDimensional ℝ (Jet j) := by
  let B := Module.finBasis ℝ E4
  let a : Jet j →ₗ[ℝ] ((Fin j → Fin (Module.finrank ℝ E4)) → ℂ) :=
    { toFun := fun A v => A (fun i => B (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective a ?_
  intro f g e
  have h : f.toMultilinearMap = g.toMultilinearMap :=
    B.ext_multilinear fun v => congrFun e v
  exact ContinuousMultilinearMap.toMultilinearMap_injective h

abbrev Jets (r : ℕ) := (j : Fin (r + 1)) → Jet j

theorem jets_proper (r : ℕ) : ProperSpace (Jets r) := by
  letI : ∀ j : Fin (r + 1), ProperSpace (Jet j) :=
    fun j => by
      letI := jet_finite j
      exact FiniteDimensional.proper_rclike ℝ (Jet j)
  unfold Jets
  infer_instance

def small (r : ℕ) (f : Test) (b : ℝ) : Prop := ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ b

theorem norm_bound {r : ℕ} {f : Test} {b : ℝ} (h : small r f b) {j : ℕ} (hj : j ≤ r) (x : E4) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ b := by
  exact le_trans (by simpa using SchwartzMap.le_seminorm ℂ 0 j f x) (h j hj)

def jet (r : ℕ) (f : Test) (x : E4) : Jets r := fun j => iteratedFDeriv ℝ j f x

theorem jet_bound {r : ℕ} {f : Test} (h : small (r + 1) f 1) (x : E4) : ‖jet r f x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => norm_bound h j.isLt.le x

theorem jet_lip {r : ℕ} {f : Test} (h : small (r + 1) f 1) (x y : E4) :
    dist (jet r f x) (jet r f y) ≤ dist x y := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j => ?_
  have hD : Differentiable ℝ (iteratedFDeriv ℝ (j : ℕ) f) :=
    ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) f.smooth'
  have L : LipschitzWith 1 (iteratedFDeriv ℝ (j : ℕ) f) := by
    apply lipschitzWith_of_nnnorm_fderiv_le hD
    intro t
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, norm_fderiv_iteratedFDeriv]
    exact norm_bound h j.isLt t
  simpa only [Pi.sub_apply, jet, NNReal.coe_one, one_mul, dist_eq_norm] using L.dist_le_mul x y

end LatticeCentre

#print axioms LatticeCentre.jet_finite
#print axioms LatticeCentre.jets_proper
#print axioms LatticeCentre.norm_bound
#print axioms LatticeCentre.jet_bound
#print axioms LatticeCentre.jet_lip
