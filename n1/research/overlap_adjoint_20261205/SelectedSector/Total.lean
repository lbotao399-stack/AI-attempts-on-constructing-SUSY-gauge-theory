import SelectedSector.Domination
import SelectedSector.Read
import Mathlib.Analysis.Normed.Module.Basic

/-! Remove the arbitrary bounded operators used in a fundamental roster.
Only the original compact words remain in the cyclic span. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

variable (b : ℕ → H) (B : ∀ l, ℕ → K l)
    (h : ∀ i j, Read μ (b i) (fun l => B l i) (b j) (fun l => B l j))
    (e : ℕ → ℕ)

include h in
theorem distance_read (i : ℕ) (a : ℕ →₀ ℂ) :
    Integrable (fun l => ‖B l i - Finsupp.linearCombination ℂ (B l ∘ e) a‖^2) μ ∧
    (∫ l, ‖B l i - Finsupp.linearCombination ℂ (B l ∘ e) a‖^2 ∂μ) =
      ‖b i - Finsupp.linearCombination ℂ (b ∘ e) a‖^2 := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  have r (k : ℕ) := (h k i).sub_right
    (Read.sum_right (b:=b ∘ e) (B:=fun l => B l ∘ e) (fun j => h k (e j)) a.support a)
  exact ((r i).sub_left (Read.sum_left (b:=b ∘ e) (B:=fun l => B l ∘ e)
    (fun k => r (e k)) a.support a)).norm_sq

include h in
theorem total_on_words
    (hD : Dense (↑(Submodule.span ℂ (range (b ∘ e))) : Set H))
    (hB : ∀ᵐ l ∂μ, Dense (↑(Submodule.span ℂ (range (B l))) : Set (K l))) :
    ∀ᵐ l ∂μ, Dense (↑(Submodule.span ℂ (range (B l ∘ e))) : Set (K l)) := by
  let M := fun l => Submodule.span ℂ (range (B l ∘ e))
  have ha (i : ℕ) : ∀ᵐ l ∂μ, B l i ∈ (M l).topologicalClosure := by
    obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (hD (b i))
    have hr (n : ℕ) : ∃ a, Finsupp.linearCombination ℂ (b ∘ e) a = w n := by
      rw [← LinearMap.mem_range,Finsupp.range_linearCombination]
      exact hw n
    choose a he using hr
    apply mem_closure_ae (fun l => B l i) (fun l => (↑(M l) : Set (K l)))
      (fun n l => Finsupp.linearCombination ℂ (B l ∘ e) (a n))
    · intro n l
      unfold M
      rw [← Finsupp.range_linearCombination]
      exact LinearMap.mem_range_self _ _
    · exact fun n => (distance_read b B h e i (a n)).1
    · simp_rw [fun n => (distance_read b B h e i (a n)).2,he]
      simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
        ((tendsto_const_nhds (x:=b i)).sub ht).norm.pow 2
  filter_upwards [ae_all_iff.2 ha,hB] with l hl hd
  have hs : Submodule.span ℂ (range (B l)) ≤ (M l).topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hl i
  intro v
  exact closure_minimal hs (M l).isClosed_topologicalClosure (hd v)

#print axioms XuGap.SelectedSector.distance_read
#print axioms XuGap.SelectedSector.total_on_words
end XuGap.SelectedSector
