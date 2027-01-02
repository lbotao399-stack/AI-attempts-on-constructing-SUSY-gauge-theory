import TargetThinRows.Reading
import TargetThinRows.Original
import TargetThinRows.Raw

/-! Recover the coefficient budget from physical lift bounds and the complete deletion price from individual bare terms. -/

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

theorem relift {g : t.Columns} {K b : ℝ} (hk : 0 ≤ K)
    (hb : g.w - 3 ≤ b) {a : Fin ν → ℂ}
    (ha : ‖a‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖) :
    ‖a‖ ≤ K * g.y h ^ b :=
  ha.trans (mul_le_mul_of_nonneg_left
    ((g.growth h).trans (Real.rpow_le_rpow_of_exponent_le (g.mesh_ge h) hb)) hk)

theorem emitted_sum {k : ℕ+} (F : Emission (A h) k) (R : Fin ν → A h)
    (a : Fin ν → ℂ) : F.emit (total R a) = ∑ j, a j • F.emit (R j) := by
  simp only [total,map_sum,map_smul]

theorem recover_tame {D : SumOf X.R} {R G : Observable (N m n)} {s : ℂ}
    (hr : Tame R) (he : pack X m n D = R - G - s • (1 : Observable (N m n))) :
    Tame G := by
  have hg : G = R - pack X m n D - s • (1 : Observable (N m n)) := by rw [he]; abel
  rw [hg]
  exact tame_difference (tame_difference hr (pack_tame _ _ _ _)) (constant_multiple s (tame_const _))

theorem raw_at {g : t.Columns} {K b C P d : ℝ} (hc : IsCutoff c) (hk : 0 ≤ K)
    (hb : g.w-3 ≤ b) {k : ℕ+} {β : ℝ} {W : Observable k}
    {F : Emission (A h) k} {R : Fin ν → A h} {a : Fin ν → ℂ}
    (hw : Tame W)
    (hd : Deleted c β (fun j => F.emit (R j)) W (g.y h) C P d)
    (ha : ‖a‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖) :
    Tame (F.emit (total R a)) ∧ latticeIntegral β c (F.emit (total R a)) = 0 ∧
    ‖latticeIntegral β c (F.emit (total R a) * W)‖ ≤
      discount ((ν:ℝ)*(K*C)) (b+P) d (g.y h) * ‖vacuum k β c‖ := by
  rw [emitted_sum]
  exact deleted_sum hc hw (zero_lt_one.trans_le (g.mesh_ge _)) hd (relift hk hb ha)

end
end TargetThinRows

#print axioms TargetThinRows.relift
#print axioms TargetThinRows.emitted_sum
#print axioms TargetThinRows.recover_tame
#print axioms TargetThinRows.raw_at
