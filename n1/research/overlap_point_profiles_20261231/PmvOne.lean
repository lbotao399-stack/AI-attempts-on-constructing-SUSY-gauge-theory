import PmvSwap
import Recon.Proof.PointVectors
import Recon.Proof.NearContinue

/-!
# The one-point identity by testing real translations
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
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

theorem point_cons (t : ℝ) (x : E4) :
    point t x = Fin.cons (up t x) (upAll t (0 : Fin 0 → Fin 4 → ℂ)) := by
  funext j
  exact Fin.cases (by rw [Fin.cons_zero]; rfl) (fun i => Fin.elim0 i) j

theorem point_mem {t : ℝ} (ht : 0 < t) (x : E4) : point t x ∈ tubeP 1 := by
  rw [point_cons]
  exact step_mem (fun i j hij => by omega) x ht

theorem pair_mem {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x y : E4) :
    pair d s x y ∈ tubeP 2 := step_mem (point_mem hs y) x hd

theorem step_cont (a : PointField T κ A) {k : ℕ} (V : Fin (k+1) → T.L)
    {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) {t : ℝ} (ht : 0 < t) :
    Continuous fun x : E4 => (A (k+1) V (Fin.cons (up t x) (upAll t z)) : T.H) :=
  (a.cont _ _).comp_continuous (PointAux.continuous_step _ _) fun x => step_mem hz x ht

theorem single : SingleClaim := by
  intro T κ A b _ a V t ht x
  let z : Fin 0 → Fin 4 → ℂ := 0
  have hz : z ∈ tubeP 0 := fun i j hij => by omega
  let W : Fin 1 → T.L := fun _ => V
  let y : T.H := T.field V (κ t) T.Ω
  rw [point_cons,← translate b.laws V b.vacuum_trans]
  refine ext_inner_left ℂ fun u => ?_
  refine congrFun (Near.eq_of_tests
    (continuous_const.inner (𝕜 := ℂ) (step_cont a W hz ht))
    (continuous_const.inner (𝕜 := ℂ) (T.U.trans_continuous y)) ?_) x
  intro h ch
  rw [a.step 0 W h ch t ht z hz,a.zero]
  change ⟪u,Band.smear T.U (κ t) (T.field V h T.Ω)⟫_ℂ = _
  rw [exchange b.laws V b.vacuum_trans,Band.smear_apply,← integral_inner (T.U.smear_integrable h _)]
  simp only [inner_smul_right,y]

#print axioms PointProfiles.point_cons
#print axioms PointProfiles.point_mem
#print axioms PointProfiles.pair_mem
#print axioms PointProfiles.step_cont
#print axioms PointProfiles.single
end PointProfiles
