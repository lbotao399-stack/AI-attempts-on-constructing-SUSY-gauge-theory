import ChargeLimit.SignedLaw

/-! Entrywise ambient calculus for the operator norm matrices used in the overlap. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def assemble (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ where
  toFun := Matrix.of
  map_add' := by intro X Y; rfl
  map_smul' := by intro s X; rfl

lemma matrix_smooth {m : ℕ} {f : E → Matrix ι ι ℂ}
    (h : ∀ i j, ContDiff ℝ m (fun X => f X i j)) : ContDiff ℝ m f := by
  have he : ContDiff ℝ m (fun X => fun i j => f X i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j
  exact (assemble ι).toContinuousLinearMap.contDiff.comp he

lemma entry_smooth (m : ℕ) (i j : ι) :
    ContDiff ℝ m (fun X : Matrix ι ι ℂ => X i j) :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff

lemma product_smooth {κ : Type} (S : Finset κ) {m : ℕ} {f : κ → E → ℂ}
    (h : ∀ i, ContDiff ℝ m (f i)) :
    ContDiff ℝ m (fun X => ∏ i ∈ S, f i X) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiff_const
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma pfaffian_smooth {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ × Bool ≃ ι) (m : ℕ) :
    ContDiff ℝ m (pfaffian e) := by
  unfold pfaffian
  exact ContDiff.sum fun s _ => contDiff_const.mul (product_smooth _
    (f:=fun i (X : Matrix ι ι ℂ) => X (e (s (i,false))) (e (s (i,true)))) fun _ => entry_smooth m _ _)

end Vacuum

end ChargeLimit.Thermal
