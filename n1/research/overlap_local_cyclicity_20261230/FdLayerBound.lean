import FdLayerPair
import FdSharpDecay
import FdHeatCommute

/-!
# Uniform two-sided graph estimate for a Euclidean insertion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

open GoT.Point

theorem layer_contract (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (k : ℕ) (v : T.U.smooth) :
    ‖(T.U.energy k (warm B h v) : T.H)‖ ≤ ‖(T.U.energy k v : T.H)‖ := by
  rw [heat_energy]
  exact ((B.read (heat t)).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    ((heat_semigroup B).1 t h.le).1 (norm_nonneg _)).trans_eq (one_mul _))

theorem layer_estimate (B : T.U.BorelCalculus) (q : TraceZero A) {N m : ℕ}
    (d : Bilateral T A V N m) (τ : ℝ) (f : Test) (v : T.U.smooth) :
    ∃ L : ℝ, ∀ (w : T.U.smooth) (t : ℝ),
      ‖layerPair B A τ V f v w t‖ ≤ decayTime t * L * ‖(T.U.energy m w : T.H)‖ := by
  obtain ⟨L,S,l,e⟩ := trace_decay q d
  refine ⟨L * sn S f * ‖(T.U.energy N v : T.H)‖,fun w t => ?_⟩
  have a : 0 ≤ sn S f := apply_nonneg _ _
  have z := decay_pos t
  unfold layerPair
  split_ifs with h
  · refine (e t f _ _).trans ?_
    rw [← mul_assoc (decayTime t),← mul_assoc (decayTime t)]
    gcongr
    · exact layer_contract B _ _ _
    exact layer_contract B _ _ _
  rw [norm_zero]
  positivity

#print axioms FieldReconstruction.layer_contract
#print axioms FieldReconstruction.layer_estimate
end FieldReconstruction
