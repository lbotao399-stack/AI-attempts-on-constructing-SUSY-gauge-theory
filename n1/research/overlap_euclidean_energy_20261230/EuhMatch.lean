import EuhChar
import EuhStrip
import EuhBoundary
import FoEEnd
import ChVRead

/-!
# Euclidean time is the spectral heat semigroup
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

variable {U : ℝ → T.H →L[ℂ] T.H}

theorem diagonal (b : Continuation T U) (B : T.U.BorelCalculus) (v : T.H)
    {t : ℝ} (ht : 0 < t) : ⟪v,U t v⟫_ℂ = ⟪v,B.read (heat t) v⟫_ℂ := by
  letI := B.finite v
  let μ := B.μ v
  let f := boundaryValue T U v v
  have k (z : ℂ) (hz : 0 < z.im) : f z = Kernel T U v v z := if_pos hz
  have d : DifferentiableOn ℂ f {z | 0 < z.im} :=
    (EuclideanEnergy.interior b v v).congr k
  have h := peak (d.sub (holomorphic μ))
    ((boundary_cont b v v).continuousOn.sub (laplace_cont μ))
    (M := ‖v‖ * ‖v‖ + ∫ _ : E4, (1 : ℝ) ∂μ)
    (by
      intro z hz
      rw [k z hz]
      apply (norm_sub_le _ _).trans
      refine add_le_add ?_ (wave_bound _ hz.le)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((b.contraction _ hz _).trans (le_of_eq ((T.U.trans _).norm_map v))) (norm_nonneg _)))
    (fun z hz => by
      dsimp only [μ]
      rw [real_boundary B v hz,sub_eq_zero]
      exact if_neg (by simp [hz])) ht
  dsimp only [μ] at h
  rw [k _ (by simpa),imaginary B v ht.le,sub_eq_zero] at h
  simpa [Kernel,Move.trans_zero] using h

theorem identify : Identification := by
  intro T U b
  refine ⟨Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U
    (EuclideanEnergy.spectrum b).2,?_⟩
  intro B t ht
  apply GoT.BorelCalculus.op_ext
  exact fun v => diagonal b B v ht

theorem formula : Formula := by
  intro T U b e
  obtain ⟨⟨B⟩,p⟩ := identify b
  refine ⟨B,fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl|h
  · rw [e,(heat_semigroup B).2.1]
    rfl
  · exact p B t h

#print axioms EuclideanHeat.diagonal
#print axioms EuclideanHeat.identify
#print axioms EuclideanHeat.formula
end EuclideanHeat
