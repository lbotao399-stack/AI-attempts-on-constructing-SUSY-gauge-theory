import ChargeLimit.AxialLimit

/-! The arithmetic restriction on the period in the index theorem
is compatible with arbitrary prescribed spacings, couplings and
physical lengths diverging at any rates. This construction makes
no estimate comparing two correlation functions at nearby periods. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Finite
open Ordered

def multiples (B : ℕ+) (a t : ℝ) : ℕ+ :=
  ⟨⌊t / ((B.val : ℝ) * 2 * a)⌋₊ + 1,Nat.succ_pos _⟩

lemma length_bound (B : ℕ+) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t < ((multiples B a t * 2 * B).val : ℝ) * a ∧
    ((multiples B a t * 2 * B).val : ℝ) * a ≤ t + B.val * 2 * a := by
  have hb : 0 < (B.val : ℝ) := Nat.cast_pos.mpr B.pos
  have hd : 0 < (B.val : ℝ) * 2 * a := by positivity
  let d := (B.val : ℝ) * 2 * a
  have e : ((multiples B a t * 2 * B).val : ℝ) * a = (⌊t / d⌋₊ + (1:ℝ)) * d := by
    simp only [PNat.mul_coe,multiples,d,Nat.cast_mul]
    norm_num
    ring
  rw [e]
  refine ⟨(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t / d)),?_⟩
  rw [add_mul,one_mul]
  exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))) _

theorem protected_sequence {a β t : ℕ → ℝ} {Z : ℕ → MatrixZ}
    (ha : ∀ n, 0 < a n) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) (hz : ∀ n, Graded (Z n))
    (ht : ∀ n, 0 ≤ t n) (htop : Tendsto t atTop atTop) :
    ∃ L : Regulators, L.a = a ∧ L.β = β ∧ L.Z = Z ∧ L.Scaling ∧ Protected L ∧
      (∀ n, L.denominator n ≠ 0) ∧ (∀ n, t n < (L.N n : ℝ) * L.a n) ∧
      Tendsto (fun n => (L.N n : ℝ) * L.a n - t n) atTop (𝓝 0) := by
  obtain ⟨B,c,hc,hW⟩ := uniform_window
  let L : Regulators := ⟨c,fun n => multiples B (a n) (t n) * 2 * B,a,β,Z⟩
  have hle (n : ℕ) : t n < (L.N n : ℝ) * L.a n := (length_bound B (ha n) (ht n)).1
  have hs : L.Scaling := ⟨hc,ha,h₀,tendsto_atTop_mono (fun n => (hle n).le) htop,hb,hz⟩
  refine ⟨L,rfl,rfl,rfl,hs,fun n => hW _,always_normalized hs,hle,?_⟩
  have hlim := h₀.const_mul ((B.val : ℝ) * 2)
  rw [mul_zero] at hlim
  apply squeeze_zero (fun n => sub_nonneg.mpr (hle n).le) _ hlim
  intro n
  rw [sub_le_iff_le_add,add_comm]
  exact (length_bound B (ha n) (ht n)).2

end ChargeLimit.Finite
