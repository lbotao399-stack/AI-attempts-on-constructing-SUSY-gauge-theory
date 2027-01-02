import TargetThinRows.Resolution

/-! Push the scalar subtraction through the full terminal density before taking any absolute values. -/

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

theorem integrated_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {f g : Ω → ℂ} {H Z a : ℝ} {s : ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hw : Integrable w μ)
    (cap : (∫ x, w x ∂μ) ≤ H * Z) (ha : 0 ≤ a)
    (hd : ∀ᵐ x ∂μ, ‖f x - s * g x‖ ≤ a * w x) :
    ‖(∫ x, f x ∂μ) - s * (∫ x, g x ∂μ)‖ ≤ H * a * Z := by
  rw [← integral_const_mul,← integral_sub hf (hg.const_mul s)]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (hf.sub (hg.const_mul s)).norm (hw.const_mul a) hd).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left cap ha).trans_eq (by ring)

theorem before_right {k : ℕ+} {β : ℝ} {F : Emission (A h) k} {W : Observable k} {x : A h}
    (hc : IsCutoff c) (hw : Tame W) (hf : Tame (F.ren x)) :
    latticeIntegral β c (F.ren x * W) =
      latticeIntegral β c (F.emit x * W) - F.extract x * latticeIntegral β c W := by
  have ht : Tame (F.emit x) := by
    have eq : F.emit x = F.ren x + F.extract x • (1 : Observable k) := (sub_add_cancel ..).symm
    rw [eq]
    exact hf.add (constant_multiple _ (tame_const _))
  rw [Emission.ren,sub_mul,smul_mul_assoc,one_mul,
    TargetThinNull.remove (A := F.emit x * W) hc β (ht.mul hw) (constant_multiple (F.extract x) hw), scale_raw]

end
end TargetThinRows

#print axioms TargetThinRows.integrated_bound
#print axioms TargetThinRows.before_right
