import XuGap.WindowProduct
import XuGap.WindowIntegral

/-!
# Designated high lines and low choices on all remaining lines

The grouped remaining coefficient is bounded twice. Its crude price
multiplies only the variation. The coefficient of the ordinary uncut
envelope still has the entire power of the small high budget.
-/

noncomputable section
namespace XuGap.Measured.Window

variable {J H I R E : Type*} [Fintype J] [DecidableEq J]
    [NormedField R] [AddCommGroup E] [Module R E]

def crude (n : ℕ) (M K : ℝ) := expense n M K * M + K

theorem low_crude (D : Reading I R E) (S : Display I H R) (l : List I)
    {M K e W δ : ℝ} (hM : 1 ≤ M) (h : S.Bounds M e δ) (u : D.envelope l K W) :
    ‖D.low S l‖ ≤ crude l.length M K := by
  have m := zero_le_one.trans hM
  have hc := cut_compare D.T D.b D.x D.ω
    (fun i j => line S.grid (S.w i j) (S.actual i j)) (fun _ _ => 0)
    l m m (fun i j => (line_norm _ _ _).trans (h.actual i j))
    (by intro i j; rw [norm_zero]; exact m)
    (by intro i j; rw [sub_zero]; exact (line_norm _ _ _).trans (h.actual i j))
    (fun k hk => (u k hk).1)
  rw [cut_empty] at hc
  have q : ‖D.low S l - D.full l‖ ≤ expense l.length M K * M := by
    exact hc.trans_eq (by unfold expense; ring)
  unfold crude
  refine le_trans ?_ (add_le_add q (u l (List.Sublist.refl _)).1)
  simpa only [sub_add_cancel] using norm_add_le (D.low S l - D.full l) (D.full l)

def markedExpense (r n : ℕ) (M K δ : ℝ) :=
  rate r M * crude n M K + δ^r * expense n M K

def markedSmall (r n : ℕ) (δ : ℝ) := δ^r * (small n δ + 1)

theorem grouped (D : Reading I R E) (S : Display I H R) (p : J → I × I) (l : List I)
    {M K e W δ : ℝ} (hM : 1 ≤ M) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h : S.Bounds M e δ) (u : D.envelope l K W) :
    heights S p (D.low S l) ≤ markedExpense (Fintype.card J) l.length M K δ * e +
        markedSmall (Fintype.card J) l.length δ * W := by
  have hc := low_crude D S l hM h u
  have h₁ := draw_reduction D S l hM he hδ hδ' h u
  have h₂ := (u l (List.Sublist.refl _)).2
  have hw : ‖D.low S l‖ ≤ expense l.length M K * e + small l.length δ * W + W := by
    refine le_trans ?_ (add_le_add h₁ h₂)
    simpa only [sub_add_cancel] using norm_add_le (D.low S l - D.full l) (D.full l)
  refine (marked S p _ he (hδ'.trans hM) h hc hw).trans_eq ?_
  unfold markedExpense markedSmall
  ring

open MeasureTheory

theorem integrated_grouped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : Ω → Reading I R E) (S : Ω → Display I H R) (p : J → I × I) (l : List I)
    {M K δ : ℝ} {e W : Ω → ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hf : AEStronglyMeasurable (fun z => heights (S z) p ((D z).low (S z) l)) μ)
    (he : Integrable e μ) (hw : Integrable W μ)
    (hb : ∀ᵐ z ∂μ, 0 ≤ e z ∧ (S z).Bounds M (e z) δ ∧ (D z).envelope l K (W z)) :
    Integrable (fun z => heights (S z) p ((D z).low (S z) l)) μ ∧
    (∫ z, heights (S z) p ((D z).low (S z) l) ∂μ) ≤
      markedExpense (Fintype.card J) l.length M K δ * (∫ z, e z ∂μ) +
      markedSmall (Fintype.card J) l.length δ * (∫ z, W z ∂μ) := by
  have hpos : ∀ z, 0 ≤ heights (S z) p ((D z).low (S z) l) :=
    fun z => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrate_cost _ (P := markedExpense (Fintype.card J) l.length M K δ)
    (Q := markedSmall (Fintype.card J) l.length δ) hf he hw (by
      filter_upwards [hb] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos z)]
      exact grouped _ _ p _ hM hz.1 hδ hδ' hz.2.1 hz.2.2)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hc

#print axioms XuGap.Measured.Window.crude
#print axioms XuGap.Measured.Window.low_crude
#print axioms XuGap.Measured.Window.markedExpense
#print axioms XuGap.Measured.Window.markedSmall
#print axioms XuGap.Measured.Window.grouped
#print axioms XuGap.Measured.Window.integrated_grouped

end XuGap.Measured.Window
