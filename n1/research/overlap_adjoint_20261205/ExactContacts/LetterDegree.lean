import ExactContacts.CurvatureDegree
import ExactContacts.Obstruction

/-!
# Every covariant difference costs two link factors in the projected scalar
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {D : ℝ → ℝ} {V : ℝ → Config n}

theorem difference_section (h : Quadratic D) (u : Curve D V) (μ : Fin 4)
    (v : ℝ → Site n → Fin 3 → ℂ) (w : ∀ y j, Section D d fun t => v t y j)
    (x : Site n) (i : Fin 3) :
    Section D (2+d) fun t => colorDiff (V t) μ (v t) x i := by
  have j (l : Link n) (y : Site n) (f g : Fin 3 → Fin 3) :
      Section D (2+d) fun t => ∑ b, (adjColor (V t l) (f b) (g b):ℂ)*v t y b :=
    Section.sum _ (fun b t => (adjColor (V t l) (f b) (g b):ℂ)*v t y b) fun b _ =>
      (adjoint_section h u l (f b) (g b)).mul (w y b)
  exact ((j (x,μ) (advance x μ) (fun _ => i) id).sub
    (j (retreat x μ,μ) (retreat x μ) id (fun _ => i))).scale _

theorem jet_section (h : Quadratic D) (u : Curve D V)
    (ds : List (Fin 4)) (μ ν : Fin 4) (x : Site n) (i : Fin 3) :
    Section D (4+2*ds.length) fun t =>
      ds.foldr (colorDiff (V t)) (fun y j => (curvatureCoord (V t) y μ ν j:ℂ)) x i := by
  induction ds generalizing x i with
  | nil => exact curvature_section h u x μ ν i
  | cons ρ es ih =>
    rw [List.length_cons,show 4+2*(es.length+1) = 2+(4+2*es.length) by omega]
    exact difference_section h u ρ (fun t =>
      es.foldr (colorDiff (V t)) (fun y j => (curvatureCoord (V t) y μ ν j:ℂ))) ih x i

theorem factor_section (h : Quadratic D) (u : Curve D V) (a : ℝ) (x : Site n) (p : Factor) :
    Section D p.1.weight fun t => scalarPart (polyAt a (V t) x (FreeAlgebra.ι ℂ p)) := by
  simp only [polyAt, FreeAlgebra.lift_ι_apply,map_smul,smul_eq_mul]
  apply Section.scale
  rcases p with ⟨(_|_),_⟩
  · simp only [factorAt,AlgHom.commutes]
    exact jet_section h u _ _ _ _ _
  simp only [factorAt,LatticeGap.row,map_sum,map_smul,scalar_letter,smul_zero,Finset.sum_const_zero]
  exact Section.const h _ _

end ExactContacts.Fluctuation
