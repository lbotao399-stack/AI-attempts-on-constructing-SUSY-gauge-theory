import TreeTail.Event

/-! A distinct crossing is needed for every charged bond. Within the bond the witnessing link can be chosen after observing the whole field. -/
namespace XuGap.TreeTail
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851
open AxialCopies (source center crosses copied bond)
open PhysicalComparison (energy bonds fluctuation perimeter term)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
variable (τ : Site m → Equiv.Perm (Fin 4))
    (R P : ℕ) (C : ℝ) (U : Config (l*m)) (V : Config m)
    (B : Finset (Link m)) (S : Finset (Plaquette m))
local notation "X" => Config (l*m) × Config m
variable (hl : 0 < l) (D : ℝ)

def witnessed (u : ℝ) (b : Link m) :=
  ∃ e : Link (l*m), crosses l m (center l) e.1 e.2 ∧ bond l m e = b ∧
    u + C * AxialSupply.curvature R (source l m e.1) U P ≤
      chord (TreePaths.reduced τ U e * (copied l (center l) V e)⁻¹)

theorem witness {u : ℝ} (hu : 0 ≤ u) {b : Link m} (h : witnessed τ R P C U V u b) :
    u ^ 2 ≤ peak τ R P C U V b := by
  obtain ⟨e,hc,rfl,h⟩ := h
  exact (pow_le_pow_left₀ hu ((le_sub_iff_add_le.mpr h).trans (le_max_right _ _)) 2).trans
    (occurrence τ R P C U V e hc)

theorem sites (A : Finset (Link m)) (s : A ⊆ B ∪ bonds S) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ b ∈ A, witnessed τ R P C U V u b) :
    A.card * u^2 ≤ total τ R P C U V B S hl D := by
  have a := Finset.sum_le_sum fun b hb => witness τ R P C U V hu (h b hb)
  rw [Finset.sum_const,nsmul_eq_mul] at a
  refine a.trans ((Finset.sum_le_sum_of_subset_of_nonneg s (fun b _ _ =>
    peak_nn τ R P C U V b)).trans ?_)
  exact (le_max_left _ _).trans (both τ R P C U V B S hl D)

theorem measurable {x : ℝ} :
    MeasurableSet {y : X | x ≤ total τ R P C y.1 y.2 B S hl D} :=
  measurableSet_le measurable_const (joint_cont τ R P C B S hl D).measurable

end
end XuGap.TreeTail
#print axioms XuGap.TreeTail.witnessed
#print axioms XuGap.TreeTail.witness
#print axioms XuGap.TreeTail.sites
#print axioms XuGap.TreeTail.measurable
