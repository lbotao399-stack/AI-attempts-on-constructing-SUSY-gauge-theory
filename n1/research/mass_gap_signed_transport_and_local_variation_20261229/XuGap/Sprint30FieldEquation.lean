import XuGap.Sprint30TwoContacts
import XuGap.Sprint30FreeDiagonal

/-! A literal FE (16) obstruction on the original four-axis AP grid.
This is a coefficient of the varied polynomial, before the occupied
functional. It does not assert noncancellation after integration. -/

noncomputable section
namespace XuGap.Sprint30.FE
open Ordered

/-- Signed coefficient functional on a degree-two word in a single
site and colour. In particular it annihilates a repeated slot. -/
def readPair (α δ u v : Spin) : ℂ :=
  (if u = α ∧ v = δ then 1 else 0) - (if v = α ∧ u = δ then 1 else 0)

/-- Read X_α ∂_k of the ordered skew bilinear. The two contributions
of the left derivative have opposite signs. -/
def deletion (α δ k : Spin) (B : Spin → Spin → ℂ) : ℂ :=
  ∑ l, (B k l - B l k) / 2 * readPair α δ α l

theorem deletion_entry {α δ : Spin} (h : α ≠ δ)
    (k : Spin) (B : Spin → Spin → ℂ) (hs : ∀ i j, B j i = -B i j) :
    deletion α δ k B = B k δ := by
  unfold deletion
  simp [readPair, h, mul_ite]
  rw [hs k δ]
  ring

/-- If a measured spin entry is nonzero then the corresponding FE
deletion row cannot vanish on all remaining spins. -/
theorem row_nonzero (K B : Spin → Spin → ℂ) (hk : ∀ i j, K j i = -K i j)
    {β j : Spin} (hg : gamma K B β j ≠ 0) :
    ∃ δ, (∑ k, K β k * B k δ) ≠ 0 := by
  by_contra! he
  apply hg
  unfold gamma
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.sum_mul]
  have hz : (∑ k, K k β * B k l) = 0 := by
    calc
      _ = ∑ k, -(K β k * B k l) := Finset.sum_congr rfl fun k _ => by
        rw [hk β k, neg_mul]
      _ = 0 := by rw [Finset.sum_neg_distrib, he, neg_zero]
  rw [hz, zero_mul]

/-- g includes the nonzero scalar profile and normalization factors in
FE (16). The vector part at equal sites is zero by Free.vector_sum_zero. -/
def onSite (n : ℕ) (g : ℂ) (K B : Spin → Spin → ℂ) (β α δ : Spin) : ℂ :=
  ∑ k, (g * (Free.diagonal n : ℂ) * K β k) * deletion α δ k B

theorem variation_survives {n : ℕ} (hn : 1 < n) {g : ℂ} (h0 : g ≠ 0)
    (K B : Spin → Spin → ℂ) (hk : ∀ i j, K j i = -K i j)
    (hs : ∀ i j, B j i = -B i j) {β j : Spin} (hg : gamma K B β j ≠ 0) :
    ∃ α δ, α ≠ δ ∧ onSite n g K B β α δ ≠ 0 := by
  obtain ⟨δ, hδ⟩ := row_nonzero K B hk hg
  obtain ⟨α, hα⟩ := exists_ne δ
  refine ⟨α, δ, hα, ?_⟩
  have hd : (Free.diagonal n : ℂ) ≠ 0 := by
    exact_mod_cast (Free.diagonal_pos hn).ne'
  have h : onSite n g K B β α δ =
      g * (Free.diagonal n : ℂ) * ∑ k, K β k * B k δ := by
    unfold onSite
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [deletion_entry hα k B hs, mul_assoc]
  rw [h]
  exact mul_ne_zero (mul_ne_zero h0 hd) hδ

end XuGap.Sprint30.FE

#print axioms XuGap.Sprint30.FE.deletion_entry
#print axioms XuGap.Sprint30.FE.row_nonzero
#print axioms XuGap.Sprint30.FE.variation_survives
