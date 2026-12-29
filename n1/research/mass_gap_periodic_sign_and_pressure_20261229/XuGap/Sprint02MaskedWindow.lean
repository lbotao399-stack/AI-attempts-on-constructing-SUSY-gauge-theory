import XuGap.Sprint02MovingCut
import XuGap.Sprint02EvenSlice

/-!
The numerical cover sum and the realized short array need not coincide.
A short roster is an arbitrary subset of signed occurrences. The estimated
part is exactly its complement plus the recorded realization error.
-/

noncomputable section
namespace XuGap.Sprint02

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup C]

def Row.short (x : Row E) (s : Set x.I) : E := ∑' i : s, x.d i
def Row.missing (x : Row E) (s : Set x.I) : ℝ := ∑' i : ↑sᶜ, ‖x.d i‖

omit [NormedSpace ℝ E] in
theorem short_defect (x : Row E) (s : Set x.I) (π₀ : E →+ C)
    {B δ : ℝ} (hπ : ∀ e, ‖π₀ e‖ ≤ B * ‖e‖) (hB : 0 ≤ B)
    (y : C) (hy : ‖y - π₀ (x.short s)‖ ≤ δ) :
    ‖y - π₀ x.total‖ ≤ δ + B * x.missing s := by
  have he : x.short s + x.short sᶜ = x.total :=
    x.absSum.of_norm.tsum_subtype_add_tsum_subtype_compl s
  have ht : ‖x.short sᶜ‖ ≤ x.missing s := norm_tsum_le_tsum_norm (x.absSum.subtype sᶜ)
  rw [← he, map_add, ← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add hy
    ((hπ _).trans (mul_le_mul_of_nonneg_left ht hB)))

open Transport
variable {G H X : ℕ → Type} [∀ n, NormedAddCommGroup (G n)] [∀ n, NormedAddCommGroup (H n)]
  [∀ n, NormedAddCommGroup (X n)] {T : Transport X C} {j N L : ℕ}
  {d p ε a b A r M B δ : ℝ}

/-- With the signed reference initialized by an odd displacement row,
the window needs only a short realization, its omitted absolute mass,
and the local singleton and mixed defects in Comparison. -/
theorem masked_window (R : Comparison T G H j d p ε)
    (h : T.Bounds R.birth N a b A) (reserve : Reserve a b A r M)
    (hb : b ≤ 1) (hj : j ≤ N) (hB : 0 ≤ B)
    (hP : ∀ x, ‖T.P j x‖ ≤ B * ‖x‖)
    (layers : ℕ → Layer L E)
    (D : Site → E) (hD : Summable (fun z => ‖D z‖)) (ho : ∀ z, D (-z) = -D z)
    (π₀ : E →+ C) (hπ : ∀ e, ‖π₀ e‖ ≤ B * ‖e‖)
    (S : Set (evolve layers (discreteRow D hD) j).2.I)
    (hy : ‖T.P j (R.y j) - π₀ ((evolve layers (discreteRow D hD) j).2.short S)‖ ≤ δ) :
    ‖T.bare R.birth N‖ ≤ b^j * (B * (p * ε * (4*d^2)^j) +
      (δ + B * (evolve layers (discreteRow D hD) j).2.missing S)) + 2 * M * r^j :=
  readback R h reserve hb hj hB hP layers _ (odd_total D hD ho) π₀
    (short_defect _ S π₀ hπ hB _ hy)

end XuGap.Sprint02

#print axioms XuGap.Sprint02.short_defect
#print axioms XuGap.Sprint02.masked_window
