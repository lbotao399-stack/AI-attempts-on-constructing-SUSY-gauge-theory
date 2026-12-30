import RlCurve
import RlModel

/-!
# Complexification preserves exactly the vanishings needed for even potentials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Polynomial

theorem complex_curve {m : ℕ} {A D : Configuration} (ψ : Fin m → Configuration)
    (h : solution true A) (g : solution true D) (P : Raw) :
    (fun c : ℂ => complexValue (A+c•D) ψ P) ∈ complexCurves (Smooth.Grassmann m) := by
  induction P using FreeAlgebra.induction with
  | grade0 x =>
    simp only [AlgHom.commutes]
    exact ccurve_const (B := Smooth.Grassmann m) _
  | grade1 i =>
    simp only [complexValue,FreeAlgebra.lift_ι_apply]
    rcases i with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
    · let p : Factor := (.curv ds ρ σ,a)
      refine Submodule.subset_span ⟨C (jet A true p) + X * C (jet D true p),1,?_⟩
      funext c
      change algebraMap ℂ (Smooth.Grassmann m) (jet (A+c•D) true p) = _
      rw [jet_add h (solution_smul g c),jet_smul g c,eval_add,eval_mul,eval_X,eval_C,eval_C,
        Algebra.smul_def,mul_one]
    · exact ccurve_const (B := Smooth.Grassmann m) _
  | add x y hx hy =>
    simp only [map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact ccurve_mul hx hy

theorem complexify {P : Raw} (h : ∀ Φ : Smooth, Φ.Free → linValue Φ P = 0) :
    complexNull P := by
  intro m A ψ a g
  have k := complex_curve ψ (projected_sol Complex.reCLM a) (projected_sol Complex.imCLM a) P
  rw [← complex_axis A]
  apply ccurve_zero k
  intro t
  rw [real_axis,projected_value _ a g]
  exact h _ (real_free _ a g)

#print axioms LinearJets.complex_curve
#print axioms LinearJets.complexify
end LinearJets
