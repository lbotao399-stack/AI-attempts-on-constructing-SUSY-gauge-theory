import Paper.Berezin
import Paper.Step03
import Paper.Step06

/-! # From the target integral to Steps 3, 4 and 6

The target reads the top exterior coefficient. The finite positivity theorem uses
a permutation sum divided by its value at C. Their nonzero conversion factor is
independent of the gauge field and of all sources.

The theory in this file uses the target variable λ directly. The doubled theory
in Paper.Block inserts the averaged field σ, whose contact terms are different.
No assumption of invertibility at an individual gauge field is made. -/

namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

namespace Berezin

/-- Multiplication by a pair source adds its matrix to the kernel. -/
theorem gaussian_add {n : Type} [Fintype n] [DecidableEq n] (M J : Matrix n n ℂ) : gaussianOn (M+J) = gaussianOn M * gaussianOn J := by
  change grassExp (form (M+J)) = grassExp (form M) * grassExp (form J)
  rw [form_add, Paper.exp_add (form_even M) (form_even J) (form_body M) (form_body J)]

/-- Source comparison before the gauge integral. Only the constant charge factor is divided out. -/
theorem pair (cut : Lattice N) (U : GaugeField N) (m : ℝ) (J : FieldOp N) :
    berezin (gaussian (onSpin chargeConj * massive cut U m) * gaussian J) =
      massIntegral N * gluinoIntegral cut U m J := by
  obtain ⟨a,_,h⟩ := gaussian_pfaffian (pairs N)
  change berezinOn (gaussianOn (onSpin chargeConj * massive cut U m) * gaussianOn J) =
    berezinOn (gaussianOn (onSpin (N:=N) chargeConj)) * gluinoIntegral cut U m J
  rw [← gaussian_add, h, h, gluinoIntegral, mul_assoc, mul_div_cancel₀ _ charge_ne]

end Berezin

/-- The exact pair-source identity after integration, using the seam of the target. -/
theorem latticeIntegral_pair (β : ℝ) (hc : IsCutoff c) (J : FieldOp N)
    (F : GaugeField (N*2) → ℂ) :
    latticeIntegral β c (fun U => F U • gaussian J) =
      massIntegral N *
      functional (wilsonFamily N β hc) (opposite N) 0 J F := by
  unfold latticeIntegral functional massIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [wilsonFamily]
  have h := Berezin.pair (opposite N) (fermionLinks U) 0 J
  rw [massless] at h
  unfold massIntegral at h
  unfold opposite at h ⊢
  rw [mul_smul_comm,map_smul,smul_eq_mul,h]
  ring

/-- The denominator in the definition of expectation is nonzero for the stated cutoff. -/
theorem latticeIntegral_one_ne (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [partition_function β hc]
  exact mul_ne_zero (finite_functional _ (wilsonFamily N β hc)).2.2.2.1.ne' mass_ne

/-- The normalization cancels the same orientation in numerator and denominator. -/
theorem expectation_pair (β : ℝ) (hc : IsCutoff c) (J : FieldOp N) (F : GaugeField (N*2) → ℂ) :
    expectation β c (fun U => F U • gaussian J) =
      functional (wilsonFamily N β hc) (opposite N) 0 J F /
      functional (wilsonFamily N β hc) (opposite N) 0 0 (fun _ => 1) := by
  rw [expectation,latticeIntegral_pair β hc,partition_function β hc,mul_comm _ (massIntegral N),
    mul_div_mul_left _ _ mass_ne]

/-- The empty word is unchanged, at every number of steps. -/
lemma pull_one (N : ℕ+) : ∀ k, pull (N:=N) (fun _ => 1) k = (fun _ => 1)
  | 0 => rfl
  | k+1 => by
    rw [pull,pull_one N k]
    funext U
    exact map_one (subst (blockGluino U))

/-- Pullback through a deterministic block map preserves order and products pointwise.
Coincident insertions are allowed. -/
theorem pull_mul (F G : GaugeField (N*2) → Grassmann N) :
    ∀ k, pull (fun U => F U * G U) k = fun U => pull F k U * pull G k U
  | 0 => rfl
  | k+1 => by
    rw [pull,pull_mul F G k]
    funext U
    exact map_mul (subst (blockGluino U)) _ _

theorem pull_ordered {ι : Type} (F : ι → GaugeField (N*2) → Grassmann N) (l : List ι) (k : ℕ) :
    pull (fun U => (l.map fun j => F j U).prod) k =
      fun U => (l.map fun j => pull (F j) k U).prod := by
  induction l with
  | nil => exact pull_one N k
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [pull_mul,ih]

/-- Step 6 for the undoubled target, normalized by the actual nonzero vacuum integral. -/
theorem block_target (N : ℕ+) (k : ℕ) (β : ℝ) (hc : IsCutoff c) :
    ∃ T : Theory N, T.Invariant ∧ T.value (fun _ => 1) ≠ 0 ∧
      ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
        T.value O = latticeIntegral β c (pull O k) ∧
        T.value O / T.value (fun _ => 1) = expectation β c (pull O k) := by
  let w := wilsonFamily (fine N k) β hc
  let cut : Lattice (fine N k) := opposite (fine N k)
  have value (O : GaugeField (N*2) → Grassmann N) (h : Tame O) :
      ((lattice cut w).blocks k).value O = latticeIntegral β c (pull O k) := by
    rw [blocks_value h]
    exact lattice_value β c w rfl _
  have vacuum := value (fun _ => 1) (tame_const _)
  rw [pull_one] at vacuum
  refine ⟨(lattice cut w).blocks k,blocks_invariant k _ (lattice_invariant cut w),?_,
    fun O h => ⟨value O h,?_⟩⟩
  · rw [vacuum]
    exact latticeIntegral_one_ne _ β hc
  · rw [value O h,vacuum]
    rfl

/-- The doubled block observable is evaluated after the fixed contact average on the fine
lattice. Its total vacuum is nonzero even if some individual fibers have zero vacuum. -/
theorem block_average (N : ℕ+) (k : ℕ) (β : ℝ) (hc : IsCutoff c) :
    let w := wilsonFamily (fine N k) β hc
    let cut : Lattice (fine N k) := opposite (fine N k)
    let T := (original cut w).blocks k
    ∃ E : Grassmann (fine N k) →ₗ[ℂ] Grassmann (fine N k),
      E 1 = 1 ∧ T.value (fun _ => 1) ≠ 0 ∧ ∀ O, Tame O →
        T.value O / T.value (fun _ => 1) = expectation β c (fun U => E (pull O k U)) := by
  intro w cut T
  obtain ⟨r,E,hr,e,comparison⟩ := original_lattice (N:=fine N k)
  have value (O : GaugeField (N*2) → Grassmann N) (h : Tame O) :
      T.value O = r * latticeIntegral β c (fun U => E (pull O k U)) := by
    unfold T
    rw [blocks_value h,comparison]
    exact congrArg (r * ·) (lattice_value β c w rfl _)
  have vacuum := value (fun _ => 1) (tame_const _)
  simp only [pull_one,e] at vacuum
  refine ⟨E,e,?_,fun O h => ?_⟩
  · rw [vacuum]
    exact mul_ne_zero hr (latticeIntegral_one_ne _ β hc)
  · rw [expectation,value O h,vacuum,mul_div_mul_left _ _ hr]

end
end Paper
