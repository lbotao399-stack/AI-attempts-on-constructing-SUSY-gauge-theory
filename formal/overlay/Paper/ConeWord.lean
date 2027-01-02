import Paper.OccupiedWord
import Paper.ConeVacuum

/-! # The physical source in the initial flow ordering

Relabel the one-particle slots and the two occupied states together.
The seam sign acts on every inserted field. The final integrals in
this file keep the smooth gauge weight of the target. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

section
variable {n k l : Type} [Fintype n] [DecidableEq n] [LinearOrder k] [Fintype k]
    [LinearOrder l] [Fintype l]

theorem raw_relabel (G : k ≃ l) (J : Op k) (i : k) (x : Wave k) :
    cartsL G (acts (raw J i) x) = acts (raw (portW G J) (G i)) (cartsL G x) := by
  unfold raw coupleRow cartsL
  rw [act_add,act_add,map_add,hoist_t _ _ (shelfG G),act_sum,act_sum,map_sum]
  congr 1
  refine Fintype.sum_equiv G _ _ fun j => ?_
  rw [act_smul,map_smul,hoist_put,act_smul]
  simp [portW]

/-- Simultaneously permute the occupied states and all ordered field operators. -/
theorem word_relabel (G : k ≃ l) (J : Op k) (g : Jᵀ = -J) (h : (portW G J)ᵀ = -portW G J)
    (R : Matrix n k ℂ) (A : Grass n) (x : Wave k) :
    cartsL G (acts (rawField J g (subst R A)) x) =
      acts (rawField _ h (subst (R.submatrix id G.symm) A)) (cartsL G x) := by
  induction A using grass_induction generalizing x with
  | one => simp
  | add B C a b =>
    rw [map_add,map_add,act_add,map_add,map_add,act_add,← a,← b]
    exact map_add (hoist G.toEmbedding ∅) _ _
  | smul c B a => rw [map_smul,map_smul,act_smul,carts_s,a,map_smul,map_smul,act_smul]
  | mul B i a =>
    rw [map_mul,map_mul,act_mul,a,map_mul,map_mul,act_mul]
    congr 1
    rw [subst_gen,subst_gen,map_sum,map_sum,act_sum,act_sum]
    unfold cartsL
    rw [map_sum]
    refine Fintype.sum_equiv G _ _ fun j => ?_
    rw [map_smul,map_smul,raw_gen,raw_gen,act_smul,act_smul,map_smul,
        submatrix_apply,Equiv.symm_apply_apply,id_eq]
    exact congrArg (fun v => R i j • v) (raw_relabel G J j x)
end

open YM.CF.Dial YM.CF.Tulip YM.CF.Cube YM.CF.Mir

/-- Same ordered product in the flow's one-particle ordering. -/
def coneOperator (A : Grassmann N) : FC (Single N) :=
  rawField _ (starC _ (unique_r N))
    (subst ((spread N (Complex.I • basis'))ᴴ.submatrix id (helix N)) A)

theorem cone_word (j : ℕ) (M : Male) (m : M.val = 1) (V : Bkg (More N))
    (h : PlaqBound matter (links V) (1/60)) (x : Stun N) (A : Grassmann N) :
    inner ℂ (mateK N) (acts (coneOperator A) (coneP j M V x)) *
      massIntegral N =
      berezin (gaussian (onSpin chargeConj * overlap (anticut N) (fun e => ofE (links V e))) * A) := by
  have c : postC x = portW (helix N).symm (Cfield (uniqueR N)) := rfl
  have t := C_skew _ (unique_r N)
  have z := word_relabel (helix N).symm _ t (starC _ (unique_r N))
    (spread N (Complex.I • basis'))ᴴ A (filled (occP (anticut N) (links V)) (Cfield (uniqueR N)))
  change _ = acts (coneOperator A) (cartsL (helix N).symm (filled (occP (anticut N) (links V)) (Cfield (uniqueR N)))) at z
  rw [coneP,bare_projection j M m V h,c,relabelF _ t (occProj _ _ h),mateK,← z]
  rw [show ∀ x y, inner ℂ (cartsL (helix N).symm x) (cartsL (helix N).symm y) = inner ℂ x y from
    fun _ _ => sigh _ _ (shelfG _) _ _]
  exact occupied_word _ _ h A

/-- Move every inserted field when passing from the target to the flow seam. -/
def sourceOperator (A : Grassmann N) : FC (Single N) :=
  coneOperator (subst (diagonal (fun i : Component N => edging (anticut N) (opposite N) i.1)) A)

theorem fine_word (j : ℕ) (M : Male) (m : M.val = 1) (U : GaugeField (N*2))
    (r : Regular (fermionLinks U)) (x : Stun N) (A : Grassmann N) :
    inner ℂ (mateK N) (acts (sourceOperator A) (coneP j M (fun e => toE (U e)) x)) *
      massIntegral N =
      berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * A) := by
  let V := fun e => toE (U e)
  have e : (fun z => ofE (links V z)) = fermionLinks U := links_is U
  have h := (same_band (links V)).mpr (e.symm ▸ r)
  have z := seam_word (anticut N) (opposite N) _ r 0 A
  dsimp only at z
  rw [massless,massless] at z
  rw [sourceOperator,cone_word j M m V h,e,z]

open MeasureTheory

variable {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    (j : ℕ) (M : Male) (m : M.val = 1) (x : GaugeField (N*2) → Stun N)
include hc m

theorem weighted_word (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) :
    (wilsonWeight β c U : ℂ) * inner ℂ (mateK N)
      (acts (sourceOperator (O U)) (coneP j M (fun e => toE (U e)) (x U))) * massIntegral N =
    integrand (opposite N) (wilsonFamily N β hc) O U := by
  change _ = (wilsonWeight β c U : ℂ) *
    berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
  by_cases w : wilsonWeight β c U = 0
  · simp [w]
  rw [mul_assoc,fine_word j M m U ((wilsonFamily N β hc).regular U w)]

theorem word_integrable {O : GaugeField (N*2) → Grassmann N} (h : Tame O) :
    Integrable (fun U => (wilsonWeight β c U : ℂ) * inner ℂ (mateK N)
      (acts (sourceOperator (O U)) (coneP j M (fun e => toE (U e)) (x U)))) (gaugeMeasure (N*2)) := by
  apply ((integrand_integrable (opposite N) (wilsonFamily N β hc) h).div_const
    (massIntegral N)).congr
  exact ae_of_all _ fun U =>
    (div_eq_iff mass_ne).mpr (weighted_word hc β j M m x O U).symm

theorem lattice_word (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β c O =
      (∫ U, (wilsonWeight β c U : ℂ) * inner ℂ (mateK N)
        (acts (sourceOperator (O U)) (coneP j M (fun e => toE (U e)) (x U))) ∂gaugeMeasure (N*2))
        * massIntegral N := by
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun U => (weighted_word hc β j M m x O U).symm)

/-- Physical smooth weight, ordered gluino insertions, division only after integration. -/
theorem word_expectation (O : GaugeField (N*2) → Grassmann N) :
    expectation β c O =
      (∫ U, (wilsonWeight β c U : ℂ) * inner ℂ (mateK N)
        (acts (sourceOperator (O U)) (coneP j M (fun e => toE (U e)) (x U))) ∂gaugeMeasure (N*2)) /
      (∫ U, (wilsonWeight β c U : ℂ) *
        inner ℂ (mateK N) (coneP j M (fun e => toE (U e)) (x U)) ∂gaugeMeasure (N*2)) := by
  have e := gauge_vacuum hc β j M m x (fun _ => 1)
  simp only [one_smul,mul_one] at e
  rw [expectation,lattice_word hc β j M m x O,e,mul_div_mul_right _ _ mass_ne]

end
end Paper.Occupied
