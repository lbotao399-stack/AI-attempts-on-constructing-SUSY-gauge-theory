import Paper.OccupiedVacuum
import Paper.Seam
import Paper.Support
import YM.CF.Dial.Cheek

/-! # The Fock vacuum with the target gauge weight

At the initial Wilson mass the relabeled vector has the required
phase on the support of the smooth weight. The extra phase of
changeM and the running gauge cutoff require separate checks. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube

/-- For the initial Wilson mass the relabeling takes the positive
spectral projection, with the seam at -1 on each axis. -/
theorem bare_projection (j : ℕ) (M : Male) (m : M.val = 1) (V : Bkg (More N))
    (h : PlaqBound matter (links V) (1/60)) :
    spar j M V = portW (helix N).symm (occP (anticut N) (links V)) := by
  unfold spar funde
  rw [if_pos m,dome_kernel,oriented_love (band matter _ _ h)]
  rfl

/-- The reference bra and the occupied vector are relabeled by the same
exterior map. The two ordering signs cancel in their inner product. -/
theorem cone_vacuum (j : ℕ) (M : Male) (m : M.val = 1) (V : Bkg (More N))
    (h : PlaqBound matter (links V) (1/60)) (x : Stun N) :
    ‖coneP j M V x‖ = 1 ∧
    inner ℂ (mateK N) (coneP j M V x) =
      gluinoIntegral (anticut N) (fun e => ofE (links V e)) 0 0 := by
  have c : postC x = portW (helix N).symm (Cfield (uniqueR N)) := rfl
  have t := C_skew _ (unique_r N)
  rw [coneP,bare_projection j M m V h,c,relabelF _ t (occProj _ _ h),carts_n,mateK]
  obtain ⟨a,b⟩ := occupied_vacuum (anticut N) (links V) h (uniqueR N)
  exact ⟨a,(sigh _ _ (shelfG _) _ _).trans b⟩

theorem smooth_cone {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField (N*2))
    (hu : U ∈ tsupport (wilsonWeight β c)) (j : ℕ) (M : Male) (m : M.val = 1)
    (x : Stun N) :
    let V := fun e => toE (U e)
    ‖coneP j M V x‖ = 1 ∧
    inner ℂ (mateK N) (coneP j M V x) =
      gluinoIntegral (anticut N) (fermionLinks U) 0 0 := by
  intro V
  have a := Wilson.support_plaquettes hc hu
  have r : Regular (fermionLinks U) := fun i k l d => (a i k l d).trans (by norm_num)
  have e : (fun z => ofE (links V z)) = fermionLinks U := links_is U
  rw [← e]
  exact cone_vacuum j M m V ((same_band _).mpr (e.symm ▸ r)) x

open MeasureTheory

/-- Link observables can use the occupied vector with the actual
seams of the flow. The smooth Wilson weight is kept on both sides. -/
theorem gauge_vacuum {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    (j : ℕ) (M : Male) (m : M.val = 1) (x : GaugeField (N*2) → Stun N)
    (F : GaugeField (N*2) → ℂ) :
    latticeIntegral (N:=N) β c (fun U => F U • (1 : Grassmann N)) =
      (∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) * F U *
        inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) (x U)) ∂gaugeMeasure (N*2))
        * massIntegral N := by
  unfold latticeIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases w : wilsonWeight β c U = 0
  · simp [w]
  have r := (wilsonFamily N β hc).regular U w
  have z := (smooth_cone hc U (subset_tsupport _ w) j M m (x U)).2
  have e := gluino_berezin (opposite N) (fermionLinks U) r 0
  rw [massless,seam_mass (opposite N) (anticut N) _ r] at e
  change (wilsonWeight β c U : ℂ) * berezin (gaussian (onSpin chargeConj *
    overlap (opposite N) (fermionLinks U)) * F U • (1 : Grassmann N)) = _
  dsimp only
  rw [mul_smul_comm,mul_one,map_smul,smul_eq_mul,e,z]
  ring

theorem gauge_positive {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    (j : ℕ) (M : Male) (m : M.val = 1) (x : GaugeField (N*2) → Stun N) :
    0 < ∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) *
      inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) (x U)) ∂gaugeMeasure (N*2) := by
  have e := gauge_vacuum hc β j M m x (fun _ => 1)
  simp only [one_smul,mul_one] at e
  rw [partition_function β hc] at e
  rw [← mul_right_cancel₀ mass_ne e]
  exact (finite_functional _ (wilsonFamily N β hc)).2.2.2.1

theorem gauge_expectation {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    (j : ℕ) (M : Male) (m : M.val = 1) (x : GaugeField (N*2) → Stun N)
    (F : GaugeField (N*2) → ℂ) :
    expectation (N:=N) β c (fun U => F U • (1 : Grassmann N)) =
      (∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) * F U *
        inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) (x U)) ∂gaugeMeasure (N*2)) /
      (∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) *
        inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) (x U)) ∂gaugeMeasure (N*2)) := by
  have e := gauge_vacuum hc β j M m x (fun _ => 1)
  simp only [one_smul,mul_one] at e
  rw [expectation,gauge_vacuum hc β j M m x F,e,mul_div_mul_right _ _ mass_ne]
end
end Paper.Occupied
