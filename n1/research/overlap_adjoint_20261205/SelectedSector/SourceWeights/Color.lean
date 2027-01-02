import SourceWeights.Near

/-! Use each scalar cover coefficient with its entire adjoint rotation. The color multiplicity is exactly three. Endpoint conditions here concern the actual sites before projection. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

variable {I : Type} [Fintype I] {target : I → Site m} {K : I → List (Lift n)}
    {R : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A)

variable {start : Site n} {stop : I → Site n} (row : Row id start stop K ρ R)

def block (K : I → List (Lift n)) (cut : ℕ) (i : Fin 3)
    (U : Config n) (v : I → Fin 3 → ℝ) :=
  ∑ k, ∑ j, value (K k) cut i j U * v k j

theorem as_block (K : I → List (Lift n)) (cut : ℕ) (i : Fin 3)
    (U : Config n) (v : I → Fin 3 → ℝ) :
    apply (fun k : I × Fin 3 => K k.1) cut i Prod.snd U (fun k => v k.1 k.2) =
      block K cut i U v := Fintype.sum_prod_type _

omit [NeZero m] in
include row in
theorem Row.colors (loc : Site n → Site m) :
    Row loc (loc start) (fun k : I × Fin 3 => loc (stop k.1)) (fun k => K k.1) ρ (3*R) := by
  refine ⟨?_,?_⟩
  · intro k a ha
    have e := row.ends k.1 a ha
    exact ⟨congrArg loc e.1,congrArg loc e.2.1,e.2.2⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left row.bound (by norm_num)

include row proj in
theorem Row.range (k : I) (h : acts (K k) cut) :
    dist (loc start) (loc (stop k)) ≤ cut := by
  obtain ⟨a,ha,le⟩ := h
  have e := row.ends k a ha
  exact Nat.cast_le.mpr ((proj _ _).trans ((Lift.dist (identity n) a e).trans le))

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.block
#print axioms XuGap.SourceWeights.as_block
#print axioms XuGap.SourceWeights.Row.colors
#print axioms XuGap.SourceWeights.Row.range
