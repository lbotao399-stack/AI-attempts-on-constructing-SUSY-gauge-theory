import AxialCopies.Ceiling

/-! The coarse test threshold may vary below k times t. A strict chart inequality and the non-strict spectral absorption hold simultaneously at the displayed positive endpoint. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open PatchGap (Bond price flipCost curlCost)
open PhysicalWindows (delay lower)
variable {S T I : Type} [Fintype S] [Fintype T] [Fintype I]
    {B F C R l : ℕ} {k t δ : ℝ} {b : Bond S T I} {s : Finset (Bond S T I)}

def slopeCap (B F C : ℕ) (k : ℝ) (s : Finset (Bond S T I)) :=
  ceiling F C s * (16*(B:ℝ)*k)

def threshold (l R B F C : ℕ) (k : ℝ) (s : Finset (Bond S T I)) :=
  min (1/(1+slopeCap B F C k s)) (delay (2*R) F C (8*l+1) (8*(2*R)+1) (slopeCap B F C k s))

theorem slopeCap_nn (hk : 0 ≤ k) : 0 ≤ slopeCap B F C k s :=
  mul_nonneg ceiling_nn (by positivity)

theorem threshold_pos (hk : 0 ≤ k) : 0 < threshold l R B F C k s := by
  have h : 0 ≤ slopeCap B F C k s := slopeCap_nn hk
  exact lt_min (by positivity) PhysicalWindows.delay_range.1

theorem reaches (hd : δ ≤ k*t) {v : ℝ} (hv : v ≤ ceiling F C s) (δ₀ : 0 ≤ δ) :
    v*(16*(B:ℝ)*δ) ≤ slopeCap B F C k s*t :=
  calc
    _ ≤ ceiling F C s * (16*(B:ℝ)*δ) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ ceiling F C s * (16*(B:ℝ)*(k*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) ceiling_nn
    _ = _ := by unfold slopeCap; ring

theorem delayed (hk : 0 ≤ k) (ht : 0 < t) (small : t ≤ threshold l R B F C k s) :
    slopeCap B F C k s*t < 1 := by
  have q := le_trans small (min_le_left _ _)
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (slopeCap_nn hk))] at q
  linarith

theorem chart (hk : 0 ≤ k) (ht : 0 < t) (small : t ≤ threshold l R B F C k s)
    (hd : δ ≤ k*t) (δ₀ : 0 ≤ δ) (h : b ∈ s) :
    price (max F C)*(16*(B:ℝ)*δ) < (b.estimate (max F C)).radius := by
  have w := (reaches (B := B) (F := F) (C := C) hd (ceiling_price h) δ₀).trans_lt
    (delayed hk ht small)
  rwa [div_mul_eq_mul_div,div_lt_iff₀ (b.estimate _).pos,one_mul] at w

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.slopeCap
#print axioms XuGap.AxialCopies.threshold
#print axioms XuGap.AxialCopies.slopeCap_nn
#print axioms XuGap.AxialCopies.threshold_pos
#print axioms XuGap.AxialCopies.reaches
#print axioms XuGap.AxialCopies.delayed
#print axioms XuGap.AxialCopies.chart
