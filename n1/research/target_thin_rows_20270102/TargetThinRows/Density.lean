import TargetThinRows.Domination
import TargetThinRows.OneLetter

/-! Use the two integrals of the original cutoff. The positive majorant controls the difference of their densities at the reference scale. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
    {t : Chain E A} {r : t.Rates} {q : r.Schedule}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ} {T : Experiment X.R E}

open MeasureTheory

theorem from_density {k : ℕ+} {β C P d H : ℝ} {F : Emission (A h) k} {W : Observable k}
    {x : A h} (hc : IsCutoff c) (hw : Tame W) (hf : Tame (F.ren x))
    (M : Mixed h q.envelope (fun s => ‖t.trace h x s‖) C P d)
    (m0 : 0 ≤ M.value 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {f g : Ω → ℂ} (a : Integrable f μ) (b : Integrable g μ) (e : Integrable w μ)
    (left : latticeIntegral β c (F.emit x * W) = ∫ z, f z ∂μ)
    (right : latticeIntegral β c W = ∫ z, g z ∂μ)
    (cap : (∫ z, w z ∂μ) ≤ H * ‖vacuum k β c‖)
    (point : ∀ᵐ z ∂μ, ‖f z - F.extract x * g z‖ ≤ (‖t.trace h x 0‖ + M.value 0) * w z) :
    Lower q c β F W x C P d H := by
  refine ⟨M,?_⟩
  rw [before_right hc hw hf,left,right]
  exact integrated_bound a b e cap (add_nonneg (norm_nonneg _) m0) point

end
end TargetThinRows

#print axioms TargetThinRows.from_density
