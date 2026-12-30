import PairedWords.Packing
import PairedWords.OpWord

/-! A regular operator exponential followed by a restricted packing, in that order, acting on a common reference ket. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A I : Type} [NormedRing A] {a b c d ε : ℝ} {x y u v : A}
variable {M : ℝ}

def unmarked [NormedAlgebra ℝ A] (L : A) (F : Finset (Finset I))
    (l : Finset I → List I) (f : I → A) :=
  NormedSpace.exp ℝ L * packing F l f

theorem unmarked_bound [NormedAlgebra ℝ A] [CompleteSpace A] [Fintype I]
    {f g : I → A} {a b : I → ℝ}
    (h : ∀ i, Charge ε (a i) (b i) (f i) (g i)) (hr : Charge ε c d x y)
    (he : 0 ≤ ε) (h₁ : ‖(1 : A)‖ ≤ 1) (F : Finset (Finset I))
    {l : Finset I → List I} (hl : ∀ s, (l s).Perm s.toList)
    (hm : Real.exp (d + ∑ i, b i) ≤ M) :
    Within M (M * ε) (unmarked x F l f) (unmarked y F l g) := by
  apply ((hr.exp he h₁).mul (charged_packing h he h₁ F hl) he).relax he
  rw [Real.exp_add] at hm
  exact (mul_le_mul_of_nonneg_left
    (weightSum_bound F fun i => (h i).2.size.trans (h i).1) (Real.exp_pos _).le).trans hm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def Packed [CompleteSpace X] (M ε : ℝ) (u v : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f g : I → Column X) (a b : I → ℝ) (x y : Column X)
    (c d : ℝ) (F : Finset (Finset I)) (l : Finset I → List I) (z : X),
    (∀ s, (l s).Perm s.toList) ∧ ‖z‖ ≤ 1 ∧ Charge ε c d x y ∧
    (∀ i, Charge ε (a i) (b i) (f i) (g i)) ∧ Real.exp (d + ∑ i, b i) ≤ M ∧
    u = unmarked x F l f z ∧ v = unmarked y F l g z

theorem Packed.ket [CompleteSpace X] {u v : X} (h : Packed M ε u v) (he : 0 ≤ ε) :
    Within M (M * ε) u v := by
  obtain ⟨I,_,f,g,a,b,x,y,c,d,F,l,z,hl,hz,hr,hg,hm,rfl,rfl⟩ := h
  have ho : ‖(1 : Column X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hh := (unmarked_bound hg hr he ho F hl hm).apply (Within.same hz)
  simpa only [mul_one,mul_zero,add_zero] using hh

#print axioms PairedWords.unmarked
#print axioms PairedWords.unmarked_bound
#print axioms PairedWords.Packed
#print axioms PairedWords.Packed.ket

end PairedWords
end
