import ChargeLimit.Current

/-! The four-point connected expression in the precise order and
with the three signs in Paper.Interacting. Only real test functions
are needed below, even for the adjoint currents. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical.Wick

variable {T : QuantumTheory}

def fourth (M : Op T →ₗ[ℂ] ℂ) (A B C D : Op T) : ℂ :=
  M (A*B*C*D) - (M (A*B)*M (C*D) - M (A*C)*M (B*D) + M (A*D)*M (B*C))

def Free (M : Op T →ₗ[ℂ] ℂ) (f g h k : Test) : Prop :=
  ∀ a b c d, parity a = true → parity b = true → parity c = true → parity d = true →
    fourth M (T.field a f) (T.field b g) (T.field c h) (T.field d k) = 0

private lemma extend {F : Test → Op T} (hF : OddForm T F)
    {f : Test} (hf : mirror f = f) (P : Op T → ℂ)
    (ha : ∀ A B, P (A+B) = P A + P B)
    (hs : ∀ (z : ℂ) A, P (z • A) = z * P A)
    (h : ∀ l, parity l = true → P (T.field l f) = 0) : P (F f) = 0 := by
  induction hF with
  | zero => simpa using hs 0 0
  | field l hl => exact h l hl
  | add _ _ ih ik => rw [ha,ih,ik,add_zero]
  | smul z _ ih => rw [hs,ih,mul_zero]
  | conj _ ih => simpa only [hf] using ih

theorem Free.extend_four {M : Op T →ₗ[ℂ] ℂ} {f g h k : Test}
    (e : Free M f g h k) (hf : mirror f = f) (hg : mirror g = g)
    (hh : mirror h = h) (hk : mirror k = k)
    {A B C D : Test → Op T} (hA : OddForm T A) (hB : OddForm T B)
    (hC : OddForm T C) (hD : OddForm T D) : fourth M (A f) (B g) (C h) (D k) = 0 := by
  refine extend hA hf (fun a => fourth M a (B g) (C h) (D k)) ?_ ?_ ?_
  · intros; simp only [fourth,add_mul,map_add]; ring
  · intros; simp only [fourth,smul_mul_assoc,map_smul,smul_eq_mul]; ring
  intro a ha
  refine extend hB hg (fun b => fourth M (T.field a f) b (C h) (D k)) ?_ ?_ ?_
  · intros; simp only [fourth,mul_add,add_mul,map_add]; ring
  · intros; simp only [fourth,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]; ring
  intro b hb
  refine extend hC hh (fun c => fourth M (T.field a f) (T.field b g) c (D k)) ?_ ?_ ?_
  · intros; simp only [fourth,mul_add,add_mul,map_add]; ring
  · intros; simp only [fourth,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]; ring
  intro c hc
  refine extend hD hk (fun d => fourth M (T.field a f) (T.field b g) (T.field c h) d) ?_ ?_ ?_
  · intros; simp only [fourth,mul_add,map_add]; ring
  · intros; simp only [fourth,mul_smul_comm,map_smul,smul_eq_mul]; ring
  exact fun d hd => e a b c d ha hb hc hd

end ChargeLimit.Physical.Wick
