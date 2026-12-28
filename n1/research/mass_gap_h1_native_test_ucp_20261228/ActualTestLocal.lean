import XuGap.ActualTestShift
import XuGap.MomentumSymbols
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap

def actualTestsIn (A : Set Momentum) : Submodule ℂ 𝓢(Momentum,ℂ) where
  carrier := {f | Function.support ⇑f ⊆ A}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    change (f+g) x ≠ 0 at hx
    by_cases h : f x ≠ 0
    · exact hf h
    · apply hg
      intro h'
      apply hx
      simp [not_ne_iff.mp h,h']
  smul_mem' := by
    intro c f hf x hx
    apply hf
    intro h
    apply hx
    change (c • f) x = 0
    simp [h]

theorem actualTestShift_mem_ball {z v : Momentum} {r R : ℝ}
    (f : 𝓢(Momentum,ℂ)) (hf : f ∈ actualTestsIn (ball z r))
    (hv : ‖v‖+r≤R) :
    actualTestShift v f ∈ actualTestsIn (ball z R) := by
  change Function.support ⇑(actualTestShift v f) ⊆ ball z R
  rw [actualTestShift_support]
  rintro x ⟨w,hw,rfl⟩
  have hh := hf hw
  rw [mem_ball,dist_eq_norm] at hh ⊢
  rw [add_sub_assoc]
  exact (norm_add_le v (w-z)).trans_lt (by linarith)

theorem actualTestShift_sum (v : Momentum) (s : Finset ℕ) (f : ℕ → 𝓢(Momentum,ℂ)) :
    actualTestShift v (∑ i ∈ s, f i)=∑ i ∈ s, actualTestShift v (f i) := by
  rw [map_sum]

theorem actualTestShift_join (v w : FourMomentum) (f : 𝓢(Momentum,ℂ)) :
    actualTestShift (jointVector v) (actualTestShift (jointVector w) f) =
      actualTestShift (jointVector (v+w)) f := by
  rw [actualTestShift_add,map_add]

#print axioms XuGap.actualTestsIn
#print axioms XuGap.actualTestShift_mem_ball
#print axioms XuGap.actualTestShift_sum
#print axioms XuGap.actualTestShift_join
end XuGap
