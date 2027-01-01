import ChargeLimit.Bulk.Rank
import ChargeLimit.Bulk.OneLink

/-! A family of independent Wilson plaquettes on a periodic four-torus, with only three missing Gaussian factors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def square (e : Edge N) (U : GaugeField N) := plaquette U e.1 e.2 (dir e.1)

lemma square_cont (e : Edge N) : Continuous (square e) := by
  unfold square plaquette
  fun_prop

lemma square_pivot {e : Edge N} (he : e ∈ pivots N) (U : GaugeField N) (z : SU2) :
    square e (changeAt e z U) = z * square e U := by
  obtain ⟨x,j⟩ := e
  obtain ⟨ha,hb,hc⟩ := exclude he (pivot.mp he).1 (pivot.mp he).2 le_rfl
  simp only [square,plaquette,miss ha,miss hb,miss hc,hit,mul_assoc]

lemma square_fixed {e f : Edge N} (he : e ∈ pivots N) (hf : f ∈ pivots N) (hne : e ≠ f)
    (ho : rank e ≤ rank f) (U : GaugeField N) (z : SU2) :
    square f (changeAt e z U) = square f U := by
  obtain ⟨x,j⟩ := f
  obtain ⟨ha,hb,hc⟩ := exclude he (pivot.mp hf).1 (pivot.mp hf).2 ho
  simp only [square,plaquette,miss ha,miss hb,miss hc,miss hne.symm]

theorem square_law (N : ℕ+) (s : ℝ) :
    (∫ U, ∏ e ∈ pivots N, Gibbs.kernel s (square e U) ∂gaugeMeasure N) =
      Gibbs.gaussian s ^ (3 * (vertices N).card) := by
  rw [← number]
  refine peel (F:=fun e U => Gibbs.kernel s (square e U)) id rank
    (fun e _ => (kernel_cont s).comp (square_cont e)) ?_ ?_
  · intro e he U
    simp only [id_eq,square_pivot he,moved]
  intro e he f hf hne ho U z
  rw [id_eq,square_fixed he hf hne ho]

end ChargeLimit.Bulk
