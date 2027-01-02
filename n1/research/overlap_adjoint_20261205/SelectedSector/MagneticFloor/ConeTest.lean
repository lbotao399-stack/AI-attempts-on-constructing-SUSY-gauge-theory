import SelectedSector.ConeWords

/-! Bound a second real-linear reading by a first reading on
the generators. Retain the complex absolute value after completion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {s : Set B}

theorem cone_test (F G : B →L[ℝ] ℂ)
    (test : ∀ z ∈ s, ‖G z‖ ≤ (F z).re)
    {z : B} (hz : z ∈ closure (coneWords s)) : ‖G z‖ ≤ (F z).re := by
  let p := {a : B | ‖G a‖ ≤ (F a).re}
  have closed : IsClosed p :=
    isClosed_le G.continuous.norm (Complex.continuous_re.comp F.continuous)
  refine closure_minimal (fun x hx => ?_) closed hz
  refine hx p (by simp [p]) (fun a ha => test a ha) ?_ ?_
  · intro a ha b hb
    simp only [p,mem_setOf_eq,map_add,Complex.add_re] at *
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  · intro t ht a ha
    change ‖G (t • a)‖ ≤ (F (t • a)).re
    rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,Complex.real_smul,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ha ht

def conePair (s : Set B) : Set (B × B) :=
  {p | p.1 ∈ s ∧ (p.2 = p.1 ∨ p.2 = -p.1)}

omit [NormedAlgebra ℝ B] in
theorem cone_pair_one (one : (1:B) ∈ s) : (1:B × B) ∈ conePair s := ⟨one,Or.inl rfl⟩

omit [NormedAlgebra ℝ B] in
theorem cone_pair_mul (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s) :
    ∀ p ∈ conePair s, ∀ q ∈ conePair s, p*q ∈ conePair s := by
  rintro ⟨x,y⟩ ⟨hx,e⟩ ⟨a,b⟩ ⟨ha,f⟩
  refine ⟨mul _ hx _ ha,?_⟩
  change y = x ∨ y = -x at e
  change b = a ∨ b = -a at f
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> simp

theorem cone_pair_test (F G : B →L[ℝ] ℂ)
    (test : ∀ z ∈ s, ‖G z‖ ≤ (F z).re)
    {z : B × B} (hz : z ∈ closure (coneWords (conePair s))) : ‖G z.2‖ ≤ (F z.1).re := by
  refine cone_test (F.comp (ContinuousLinearMap.fst ℝ B B))
    (G.comp (ContinuousLinearMap.snd ℝ B B)) ?_ hz
  intro a ha
  change ‖G a.2‖ ≤ (F a.1).re
  rcases ha.2 with h|h
  · rw [h]; exact test _ ha.1
  · rw [h,map_neg,norm_neg]; exact test _ ha.1

#print axioms XuGap.SelectedSector.cone_test
#print axioms XuGap.SelectedSector.conePair
#print axioms XuGap.SelectedSector.cone_pair_one
#print axioms XuGap.SelectedSector.cone_pair_mul
#print axioms XuGap.SelectedSector.cone_pair_test
end XuGap.SelectedSector
