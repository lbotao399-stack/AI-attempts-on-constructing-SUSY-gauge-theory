import PtwoEnd
import PvwExpand

/-!
# Four Euclidean insertions with the reflected labels in the original order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {m p : ℕ} {r d : ℝ}

theorem read_pair (b : Built S G o M) (W V : Label) :
    ![M.T.star (M.read W),M.read V] = M.read ∘ pairLabels o W V := by
  rw [b.star]
  funext i
  fin_cases i <;> rfl

theorem words_pair (z : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : 0 < d) (W V : Label) (s t u v : Site) :
    ⟪pairVector A r d (M.read W) (M.read V) s t,
      pairVector A r d (M.read W) (M.read V) u v⟫_ℂ =
      G 4 (joined (second r d s t) (second r d u v))
        (labels o (pairLabels o W V) (pairLabels o W V)) := by
  unfold pairVector
  rw [read_pair z]
  exact joint z hk a _ _ _ _ (second_mem hr hd _ _) (second_mem hr hd _ _)

theorem diagonal (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : 0 < d) (P : Probes m p) (W V : Label) :
    ⟪representative A P r d (M.read W) (M.read V),representative A P r d (M.read W) (M.read V)⟫_ℂ =
      squareTable G o P r d W V := by
  simp only [representative,sum_inner,inner_smul_left]
  simp only [squareTable,inner_sum,inner_smul_right,Finset.mul_sum,words_pair b hk a hr hd W V]

theorem square_norm (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : 0 < d) (P : Probes m p) (W V : Label) :
    (squareTable G o P r d W V).re =
      ‖representative A P r d (M.read W) (M.read V)‖ ^ 2 := by
  rw [← diagonal b hk a hr hd,inner_self_eq_norm_sq_to_K]
  norm_cast

#print axioms PointProfiles.read_pair
#print axioms PointProfiles.words_pair
#print axioms PointProfiles.diagonal
#print axioms PointProfiles.square_norm
end PointProfiles
