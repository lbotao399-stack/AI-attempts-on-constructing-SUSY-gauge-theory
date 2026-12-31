import SliGram
import PfRead

/-!
# Exact four-point readings with independently shifted bra and ket
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {w : Window} {m : ℕ} {r d : ℝ}


theorem block_pair (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : w.hi < d) (W V : Label) (f g : Probe w) {x y u v : E4}
    (hx : x ∈ tsupport f.f) (hy : y ∈ tsupport f.f)
    (hu : u ∈ tsupport g.f) (hv : v ∈ tsupport g.f) :
    ⟪block A r d w (M.read W) (M.read V) x y,block A r d w (M.read W) (M.read V) u v⟫_ℂ =
      conj (factor r) * (factor r * G 4 (joined (pairAt r d x y) (pairAt r d u v))
        (PointProfiles.labels o (pairLabels o W V) (pairLabels o W V))) := by
  rw [block,block,inner_smul_left,inner_smul_right,← second_exact r d f hx hy,
    ← second_exact r d g hu hv,pairVector,pairVector,read_pair b]
  exact congrArg (fun z => conj (factor r) * (factor r * z))
    (joint b hk a _ _ _ _ (positive_tube hr hd x y) (positive_tube hr hd u v))

theorem packets_square (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : w.hi < d) (P : Fin m → Probe w) (W V : Label) :
    ⟪packets A P r d (M.read W) (M.read V),packets A P r d (M.read W) (M.read V)⟫_ℂ =
      quartet G o P r d W V := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have c := block_cont a hr hd (M.read W) (M.read V)
  rw [packets,sum_inner,quartet]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [assemble_left (P j) c]
  refine support_right (P j) fun x hx => support_left (P j) fun y hy => ?_
  rw [assemble_right (P k) c]
  exact support_left (P k) fun _ hu => support_right (P k) fun _ hv =>
    block_pair b hk a hr hd W V (P j) (P k) hx hy hu hv

theorem quartet_norm (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : w.hi < d) (P : Fin m → Probe w) (W V : Label) :
    (quartet G o P r d W V).re = ‖packets A P r d (M.read W) (M.read V)‖ ^ 2 := by
  rw [← packets_square b hk a hr hd,inner_self_eq_norm_sq_to_K]
  norm_cast

#print axioms SmoothProfiles.block_pair
#print axioms SmoothProfiles.packets_square
#print axioms SmoothProfiles.quartet_norm
end SmoothProfiles
