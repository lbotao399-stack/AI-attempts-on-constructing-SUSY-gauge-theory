import TargetThinRows.Scaling

/-! Recover tameness by inverting the same ascent. This also covers singular linear combinations and the zero space. -/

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

theorem bare_split {F : Emission (A h) (N m n)} {δ : E → ℂ}
    (reg : Registered (m := m) (n := n) t T F δ) (x : A h) :
    let v := (t.ascend h).symm (t.effective h x)
    pack X m n (row T v) =
      F.emit x - F.ren (t.error h x) - (F.extract x - δ v) • (1 : Observable (N m n)) := by
  intro v
  rw [reg v,F.undo x]
  simp only [v,ContinuousLinearEquiv.apply_symm_apply,Chain.error]

theorem tame_error {F : Emission (A h) (N m n)} {δ : E → ℂ}
    (reg : Registered (m := m) (n := n) t T F δ) {x : A h} (hr : Tame (F.emit x)) :
    Tame (F.ren (t.error h x)) :=
  recover_tame hr (bare_split reg x)

theorem one_letter {k : ℕ+} {β C P d H K J : ℝ} {F : Emission (A h) k}
    {x : A h} {W : Observable k} {z : ℂ}
    (bound : Uniform 1 C P d H K J) (he : q.envelope 0 ≤ H)
    (hp : t.price h x ≤ q.C (h-1)) (ha : ‖z‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖)
    (low : Lower q c β F W (t.error h x) C P d H) :
    ‖z * latticeIntegral β c (F.ren (t.error h x) * W)‖ ≤
      J * q.y h ^ (-(1/20:ℝ)) * ‖vacuum k β c‖ := by
  have hs : errorWord t (fun _ : Fin 1 => x) (fun _ => z) = z • t.error h x := by
    simp [errorWord]
  have hi := bound (q := q) (R := fun _ => x) (a := fun _ => z)
    (c := c) (β := β) (F := F) (W := W) he (fun _ => hp)
    (by exact (pi_norm_le_iff_of_nonneg ((norm_nonneg z).trans ha)).mpr (fun _ => ha))
    (hs.symm ▸ lower_scale low z)
  rw [hs] at hi
  change ‖latticeIntegral β c (F.corrected (z • t.error h x) * W)‖ ≤ _ at hi
  rw [map_smul,smul_mul_assoc,scale_raw] at hi
  exact hi

end
end TargetThinRows

#print axioms TargetThinRows.bare_split
#print axioms TargetThinRows.tame_error
#print axioms TargetThinRows.one_letter
