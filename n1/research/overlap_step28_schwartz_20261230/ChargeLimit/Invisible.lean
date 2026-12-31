import ChargeLimit.Silent
import ChargeLimit.Mix

/-! Adding a multiple of a zero-charge current cannot perturb even
the *finite* mixed or pure test, also when the other current is not
conserved. The outer radius covers both finite inner factors. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {L M : ℕ → Op T} {n : ℕ}

lemma delta_shift (J K A : Op T) (s r : ℂ) (h : δ K A s = 0) :
    δ (J + r • K) A s = δ J A s := by
  have he := Monomials.delta_first A s J K 1 r
  simpa only [one_smul,h,smul_zero,add_zero] using he

lemma delta_nested (H A B : Op T) (s : ℂ) (h : δ H A (-1) = 0) (k : δ H B s = 0) :
    δ H (δ A B s) (-s) = 0 := by
  have ha := δ_mul H A B (-1) s
  have hb := δ_mul H B A s (-1)
  rw [neg_one_mul,h,k,zero_mul,mul_zero,smul_zero,zero_add] at ha
  rw [mul_neg_one,h,k,zero_mul,mul_zero,smul_zero,zero_add] at hb
  change δ H (A*B - s • (B*A)) (-s) = 0
  rw [δ_sub,δ_scale,ha,hb,smul_zero,sub_zero]

def OddCuts (J : ℕ → Op T) : Prop :=
  ∃ G : Test → Op T, OddForm T G ∧ ∀ n, J n = G (standard n)

lemma odd_left (T : QuantumTheory) (z y : ℂ) (α : Fin 2) :
    OddCuts (leftTest T z y α) :=
  ⟨_,current_odd T z y 3 (Fin.castAdd 2 α),fun _ => rfl⟩

lemma odd_right (T : QuantumTheory) (z y : ℂ) (α : Fin 2) :
    OddCuts (rightTest T z y α) :=
  ⟨_,star_odd T z y 3 (Fin.castAdd 2 α),fun _ => rfl⟩

lemma Silent.outer (h : Silent L) {J : ℕ → Op T} (hj : OddCuts J)
    (l : Paper.Field) {f : Test} (hf : f ∈ supported n) :
    δ (L (outerIndex n)) (δ (J (innerIndex n)) (T.field l f)
      (sign (parity l))) (-(sign (parity l))) = 0 := by
  obtain ⟨G,ho,hG⟩ := hj
  have hn : n ≤ coverRadius (innerIndex n) := by unfold coverRadius innerIndex; omega
  rw [hG]
  exact delta_nested _ _ _ _ (h.odd ho (standard_covered _)) (h _ _ _ (supported.mono hf hn))

lemma double_shift {J K : ℕ → Op T} (hj : OddCuts J) (hk : OddCuts K)
    (hl : Silent L) (hm : Silent M) (r s : ℂ)
    (l : Paper.Field) {f : Test} (hf : f ∈ supported n) :
    doubleAt (J + r • L) (K + s • M) n l f = doubleAt J K n l f := by
  simp only [doubleAt,twice,Pi.add_apply,Pi.smul_apply]
  rw [delta_shift _ _ _ _ _ (hm n l _ hf),delta_shift _ _ _ _ _ (hl n l _ hf),
    delta_shift _ _ _ _ _ (hl.outer hk l hf),delta_shift _ _ _ _ _ (hm.outer hj l hf)]

end ChargeLimit.Physical
