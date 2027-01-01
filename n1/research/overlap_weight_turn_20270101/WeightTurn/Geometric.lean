import WeightTurn.Rescale

/-! The dilation of the curved connection. Both commutators and every derivative in the ordered list scale with their full geometrical weight. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

variable (t : ℝ) (Φ : Smooth)

theorem cov (a : Fin 4) {v : Vec} (h : ContDiff ℝ ∞ v) :
    (field t Φ).cov a (pullVec t v) = fun x => (t:ℂ)^2 • pullVec t (Φ.cov a v) x := by
  funext x
  unfold Smooth.cov
  rw [pull_partial t a h, potential, cross_smul_left, ← smul_add]
  rfl

theorem covs (ds : List (Fin 4)) {v : Vec} (h : ContDiff ℝ ∞ v) :
    (field t Φ).covs ds (pullVec t v) =
    fun x => (t:ℂ)^(2 * ds.length) • pullVec t (Φ.covs ds v) x := by
  induction ds with
  | nil => funext x; simp [Smooth.covs]
  | cons a ds ih =>
    change (field t Φ).cov a ((field t Φ).covs ds (pullVec t v)) = _
    rw [ih]
    refine (covs_smul (field t Φ) _ (pull_s t (covs_smooth Φ ds h)) [a]).trans ?_
    funext x
    change (t:ℂ)^(2 * ds.length) • (field t Φ).cov a (pullVec t (Φ.covs ds v)) x = _
    rw [cov t Φ a (covs_smooth Φ ds h), smul_smul, List.length_cons,Nat.mul_succ,pow_add];rfl

theorem field_curv (a b : Fin 4) : (field t Φ).curvature a b =
    fun x => (t:ℂ)^4 • pullVec t (Φ.curvature a b) x := by
  funext x
  unfold Smooth.curvature
  rw [potential, potential, partialD_smul _ (pull_s t (pot_smooth Φ _)),
    partialD_smul _ (pull_s t (pot_smooth Φ _)),pull_partial t _ (pot_smooth Φ _),
    pull_partial t _ (pot_smooth Φ _)]
  simp only [cross_smul_left, cross_smul_right, smul_smul]
  rw [← pow_add, ← smul_sub, ← smul_add]
  rfl

end WeightTurn

#print axioms WeightTurn.cov
#print axioms WeightTurn.covs
#print axioms WeightTurn.field_curv
