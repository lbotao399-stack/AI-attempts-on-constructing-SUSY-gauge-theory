import TargetThinRows.Insertion
import TargetThinRows.Separated

/-! Final readings after treating every possible mixed birth on the same ladder. -/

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

def Lower (q : r.Schedule) {k : ℕ+} (c : SU2 → ℝ) (β : ℝ)
    (F : Emission (A h) k) (W : Observable k) (x : A h) (C P d H : ℝ) : Prop :=
  ∃ M : Mixed h q.envelope (fun s => ‖t.trace h x s‖) C P d,
    ‖latticeIntegral β c (F.ren x * W)‖ ≤
      H * (‖t.trace h x 0‖ + M.value 0) * ‖vacuum k β c‖

theorem read_uniform {C P d H K : ℝ} (hd : 0 < d) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (ν : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
      {t : Chain E A} {r : t.Rates} {q : r.Schedule} {h : ℕ}
      {k : ℕ+} {c : SU2 → ℝ} {β : ℝ} {F : Emission (A h) k} {W : Observable k}
      {R : Fin ν → A h} {a : Fin ν → ℂ},
      q.envelope 0 ≤ H → (∀ j, t.price h (R j) ≤ q.C (h-1)) →
      ‖a‖ ≤ K * ‖(t.ascend h).toContinuousLinearMap‖ →
      Lower q c β F W (errorWord t R a) C P d H →
      ‖latticeIntegral β c (F.ren (errorWord t R a) * W)‖ ≤
        J * q.y h ^ (-(1/20:ℝ)) * ‖vacuum k β c‖ := by
  obtain ⟨D,hD,hdamp⟩ := all_mixed (C := C) (p := P) hd
  refine ⟨H * (H+D) * (ν*K), by positivity, ?_⟩
  intro E _ _ A _ _ t r q h k c β F W R a he hp ha low
  obtain ⟨M,hm⟩ := low
  let z := (ν:ℝ) * K * q.y h ^ (-(1:ℝ)/20)
  have hy := q.y_pos h
  have hz : 0 ≤ z := by unfold z; positivity
  have hi : ∀ s ≤ h, ‖t.trace h (errorWord t R a) s‖ ≤ z * q.envelope s :=
    fun _ hs => q.family R hp hk ha hs
  have ho := (hi 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left he hz)
  have hb := hdamp M hz (fun s _ => q.env_nonneg s) hi
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add ho hb) hh).trans_eq ?_
  dsimp [z]
  rw [neg_div]
  ring

end
end TargetThinRows

#print axioms TargetThinRows.Lower
#print axioms TargetThinRows.read_uniform
