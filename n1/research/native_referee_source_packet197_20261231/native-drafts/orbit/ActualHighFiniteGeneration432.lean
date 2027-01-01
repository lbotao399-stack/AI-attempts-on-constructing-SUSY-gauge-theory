import ActualGeneratedAngularWord432
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Finite actual high-generation source binding: one common
coefficient roster for all prescribed spectators. The normalized
higher-projector/Taylor columns must be the true tuned physical
directions (including lower corrections and null directions).
The result does not replace them by free formal representations. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex
open scoped BigOperators
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {J : Type} [Fintype J]

abbrev LocalWordCombination (V : Type) := Word V →₀ ℂ

/-- Linear read into the actual selected reflection Hilbert space,
with the same left/right spectators for every coefficient. -/
def actualLocalRead (vec : Word V → H)
    (prefix suffix : J → Word V) (j : J) : LocalWordCombination V →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ fun w => vec (prefix j ++ w ++ suffix j)

/-- Elementary finite-dimensional inverse estimate for the actual
normalized column matrix A=I+error. No claim that free rank alone
pays the actual physical null/source matrix. -/
theorem actualNormalizedColumnInverse {d : ℕ}
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (hs : ∀ x, ‖A x-x‖ ≤ (1/2:ℝ)*‖x‖) (v : Fin d → ℂ) :
    ∃ x, A x=v ∧ ‖x‖ ≤ 2*‖v‖ := by
  have hinj : Function.Injective A := by
    intro x y hxy
    have hz : A (x-y)=0 := by rw [map_sub,hxy,sub_self]
    have hh := hs (x-y)
    rw [hz,zero_sub,norm_neg] at hh
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    linarith [norm_nonneg (x-y)]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) v
  refine ⟨x,hx,?_⟩
  have hb : x = A x-(A x-x) := by abel
  have hh := norm_sub_le (A x) (A x-x)
  rw [← hb,hx] at hh
  linarith [hs x]

/-- Literal finite tuned basis contraction into simultaneous
local lower-word approximants. J is the original finite list of
spectators: in the angular source each row of the eight-field
shell multiplied by the untouched high word is one element of J.
A_i column includes actual measured retained derivatives, not
a freely chosen new label normalization. -/
theorem actualTunedBasisLowerRead {d : ℕ}
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (colError : ∀ a, ‖A a-a‖ ≤ (1/2:ℝ)*‖a‖)
    (read : (Fin d → ℂ) →ₗ[ℂ] (J → H))
    (vec : Word V → H) (prefix suffix : J → Word V)
    (allowed : Set (Word V))
    (C : Fin d → LocalWordCombination V)
    (hC : ∀ i, C i ∈ Finsupp.supported ℂ ℂ allowed)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (column : ∀ i j,
      ‖read (A (Pi.single i 1)) j -
        actualLocalRead vec prefix suffix j (C i)‖ ≤ δ)
    (v : Fin d → ℂ) :
    ∃ B : LocalWordCombination V, B ∈ Finsupp.supported ℂ ℂ allowed ∧
      ∀ j, ‖read v j - actualLocalRead vec prefix suffix j B‖ ≤
        2*(d:ℝ)*‖v‖*δ := by
  classical
  obtain ⟨a,ha,hab⟩ := actualNormalizedColumnInverse A colError v
  let B : LocalWordCombination V := ∑ i, a i • C i
  refine ⟨B, Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (hC i)), ?_⟩
  intro j
  have he : (∑ i : Fin d, a i • (Pi.single i 1 : Fin d → ℂ))=a := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',
      mul_one]
  have hr : read v j =
      ∑ i, a i • read (A (Pi.single i 1)) j := by
    have hh := congrArg (fun x : Fin d → ℂ => read (A x) j) he
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,ha] using hh.symm
  have hB : actualLocalRead vec prefix suffix j B =
      ∑ i, a i • actualLocalRead vec prefix suffix j (C i) := by
    simp only [B,map_sum,map_smul]
  rw [hr,hB,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i, ‖a i • (read (A (Pi.single i 1)) j -
        actualLocalRead vec prefix suffix j (C i))‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖read (A (Pi.single i 1)) j -
        actualLocalRead vec prefix suffix j (C i)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ i, ‖a i‖ * δ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (column i j) (norm_nonneg _)
    _ = (∑ i, ‖a i‖)*δ := by rw [Finset.sum_mul]
    _ ≤ ((d:ℝ)*‖a‖)*δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      simpa only [Fintype.card_fin,nsmul_eq_mul] using Pi.sum_norm_apply_le_norm a
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ (d:ℝ))
      have hh' := mul_le_mul_of_nonneg_right hh hδ
      convert hh' using 1 <;> ring

/-- Exact macroscopic assembly of actual Taylor pieces, all on the
physical mid-grid and one common lower-word roster. L is a finite
set of roots (not an independent law per root). Each actual local
read X_z already includes the chronological scalar cancellation and
full normalized retained coefficients. -/
theorem actualTaylorMacroLowerRead {L : Type} [Fintype L]
    (X : L → J → H) (full remainder : J → H)
    (vec : Word V → H) (prefix suffix : J → Word V)
    (allowed : Set (Word V))
    (a : L → ℂ) (C : L → LocalWordCombination V)
    (hC : ∀ z, C z ∈ Finsupp.supported ℂ ℂ allowed)
    (δ A e : ℝ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hcoef : ∀ z, ‖a z‖ ≤ A)
    (hlocal : ∀ z j,
      ‖X z j - actualLocalRead vec prefix suffix j (C z)‖ ≤ δ)
    (hfull : ∀ j, full j = remainder j + ∑ z, a z • X z j)
    (hrem : ∀ j, ‖remainder j‖ ≤ e) :
    ∃ B : LocalWordCombination V, B ∈ Finsupp.supported ℂ ℂ allowed ∧
      ∀ j, ‖full j-actualLocalRead vec prefix suffix j B‖ ≤
        e+(Fintype.card L:ℝ)*A*δ := by
  classical
  let B : LocalWordCombination V := ∑ z, a z • C z
  refine ⟨B,Submodule.sum_mem _ (fun z _ =>
    Submodule.smul_mem _ _ (hC z)),?_⟩
  intro j
  rw [hfull]
  have hh : actualLocalRead vec prefix suffix j B =
      ∑ z, a z • actualLocalRead vec prefix suffix j (C z) := by
    simp only [B,map_sum,map_smul]
  rw [hh,add_sub_assoc,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ‖remainder j‖ + ‖∑ z, a z •
        (X z j-actualLocalRead vec prefix suffix j (C z))‖ := norm_add_le _ _
    _ ≤ e + ∑ z, ‖a z • (X z j-
        actualLocalRead vec prefix suffix j (C z))‖ := by
      exact add_le_add (hrem j) (norm_sum_le _ _)
    _ ≤ _ := by
      apply add_le_add_left
      calc
        _ ≤ ∑ _z : L, A*δ := by
          apply Finset.sum_le_sum
          intro z _
          rw [norm_smul]
          exact mul_le_mul (hcoef z) (hlocal z j) (norm_nonneg _) hA
        _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- A single Finsupp approximant is shared by the entire finite list
of actual norm tests. Converting its support to Fin m produces the
literal finite combination used by actualGeneratedShellZero. -/
theorem actualCombinationToFiniteRoster
    (vec : Word V → H) (prefix suffix : J → Word V)
    (allowed : Set (Word V)) (B : LocalWordCombination V)
    (hB : B ∈ Finsupp.supported ℂ ℂ allowed) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (w : Fin m → Word V),
      (∀ i,w i ∈ allowed) ∧
      ∀ j, actualLocalRead vec prefix suffix j B =
        ∑ i, c i • vec (prefix j ++ w i ++ suffix j) := by
  classical
  let e : Fin B.support.card ≃ ↥B.support := by
    simpa using (Fintype.equivFin ↥B.support).symm
  -- Use the finite support subtype as the exact common roster.
  let w : Fin B.support.card → Word V := fun i => (e i).val
  refine ⟨B.support.card,fun i => B (w i),w,?_,?_⟩
  · intro i
    exact (Finsupp.mem_supported ℂ B).mp hB (e i).2
  · intro j
    rw [actualLocalRead,Finsupp.linearCombination_apply,Finsupp.sum]
    rw [← Finset.sum_attach]
    exact (e.sum_comp (fun z : ↥B.support =>
      B z.val • vec (prefix j ++ z.val ++ suffix j))).symm

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualNormalizedColumnInverse
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualTunedBasisLowerRead
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualTaylorMacroLowerRead
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualCombinationToFiniteRoster
