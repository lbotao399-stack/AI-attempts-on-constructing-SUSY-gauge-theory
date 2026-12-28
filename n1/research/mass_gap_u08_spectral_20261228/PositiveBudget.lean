import XuGap.PairIntegration

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# An integrated bound through one nonnegative majorant

Pointwise choices need no regularity to satisfy a common majorant.
The integral conclusion is obtained once measurability is proved.
-/

open MeasureTheory

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {F G : T → ℝ} {A B : ℝ}

def Budget (μ : Measure T) (F : T → ℝ) (A : ℝ) : Prop :=
  ∃ g : T → ℝ, Integrable g μ ∧ (∀ t, F t ≤ g t) ∧ (∫ t, g t ∂μ) ≤ A

theorem Budget.of_integral (h : Integrable F μ) (d : (∫ t, F t ∂μ) ≤ A) :
    Budget μ F A :=
  ⟨F,h,fun _ => le_rfl,d⟩

theorem Budget.weaken (h : Budget μ F A) (q : ∀ x, G x ≤ F x) : Budget μ G A := by
  obtain ⟨g,k,d,e⟩ := h
  exact ⟨g,k,fun x => (q x).trans (d x),e⟩

theorem Budget.add (h : Budget μ F A) (k : Budget μ G B) :
    Budget μ (fun x => F x + G x) (A+B) := by
  obtain ⟨f,hf,a,u⟩ := h
  obtain ⟨g,hg,b,v⟩ := k
  exact ⟨fun x => f x + g x,hf.add hg,fun x => add_le_add (a x) (b x),
    (integral_add hf hg).trans_le (add_le_add u v)⟩

theorem Budget.scale (h : Budget μ F A) {c : ℝ} (p : 0 ≤ c) :
    Budget μ (fun x => c * F x) (c*A) := by
  obtain ⟨g,k,d,e⟩ := h
  exact ⟨fun x => c * g x,k.const_mul c,fun x => mul_le_mul_of_nonneg_left (d x) p,
    (integral_const_mul c g).trans_le (mul_le_mul_of_nonneg_left e p)⟩

theorem Budget.sum {I : Type} (S : Finset I) {f : I → T → ℝ} {a : I → ℝ}
    (h : ∀ i ∈ S, Budget μ (f i) (a i)) :
    Budget μ (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Budget.of_integral (integrable_zero _ _ _) (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Budget.integrate (h : Budget μ F A) (f : Measurable F) (p : ∀ x, 0 ≤ F x) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ A := by
  obtain ⟨g,k,d,e⟩ := h
  have hf : Integrable F μ := k.mono' f.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (p x)).trans_le (d x))
  exact ⟨hf,(integral_mono hf k d).trans e⟩

#print axioms XuGap.OriginalMeasure.Occupied.Budget.of_integral
#print axioms XuGap.OriginalMeasure.Occupied.Budget.weaken
#print axioms XuGap.OriginalMeasure.Occupied.Budget.add
#print axioms XuGap.OriginalMeasure.Occupied.Budget.scale
#print axioms XuGap.OriginalMeasure.Occupied.Budget.sum
#print axioms XuGap.OriginalMeasure.Occupied.Budget.integrate

end XuGap.OriginalMeasure.Occupied
