import ChargeLimit.JointLaw.Compact

/-! No loss of rank occurs upon extraction. The two Weyl sectors have opposite alternating factors and a common positive matrix. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Haar (Face)
open Matrix
open Plaquette (Mode chiralize canonical)
open Plaquettes (Path critical)
open scoped SchwartzMap
variable {R : ℝ} {N : ℕ+} {c : SU2 → ℝ} {L : Ordered.Regulators}
  {A B : Matrix Face Face ℝ} {p q : Face}
variable {n : ℕ → ℕ+} {a β : ℕ → ℝ}

theorem positive (h : Path atTop n a β c R)
    (ht : Tendsto (blocks n β c) atTop (𝓝 A)) : A.PosDef := by
  obtain ⟨H⟩ := spectral h.cutoff h.nonneg
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    refine tendsto_nhds_unique (Plaquette.entries.mp ht j i)
      ((Plaquette.entries.mp ht i j).congr fun r => ?_)
    simp only [blocks,normalized,Matrix.smul_apply,block _ h.cutoff,symmetric _ _ _ i j]
  have he := (limit_bounds H h ht w).1
  rw [show star w = w from star_trivial _]
  exact (mul_pos H.pos (sum_sq_pos hw)).trans_le he

theorem nonsingular (h : Path atTop n a β c R)
    (ht : Tendsto (blocks n β c) atTop (𝓝 A)) (s : Bool) :
    IsUnit (chiralize s A) ∧ (chiralize s A).det = (A.det : ℂ)^2 :=
  ⟨Plaquette.chiralize_unit _ (positive h ht),Plaquette.chiralize_det _ _⟩

lemma opposite (A : Matrix Face Face ℝ) :
    chiralize false A = -chiralize true A := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  rw [Plaquette.chiralize_apply,Matrix.neg_apply,Plaquette.chiralize_apply]
  fin_cases k <;> fin_cases l <;> simp [Plaquette.omega,Plaquette.spin,chargeConj]

end ChargeLimit.JointLaw
