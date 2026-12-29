import Mathlib

/-! Actual curvature slot radius may include its full intrinsic
loop length, not just anchor distance. Complete radius retains
this at each mark, with the root-transfer triangle. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRadius948
open scoped BigOperators
variable {X M:Type*}

def completeRadius (d:X→X→ℝ) (ρ:X→M→ℝ) (x y:X) (l:List M):ℝ :=
  d x y+(l.map (ρ x)).sum

theorem mark_shift_sum (d:X→X→ℝ) (ρ:X→M→ℝ)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (x y:X) :
    ∀ l:List M,(l.map (ρ x)).sum≤(l.length:ℝ)*d x y+(l.map (ρ y)).sum := by
  intro l
  induction l with
  | nil=>simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hρ x y m]

theorem completeRadius_nonneg (d:X→X→ℝ) (ρ:X→M→ℝ)
    (hd:∀ x y,0≤d x y) (hρ:∀ x m,0≤ρ x m) (x y:X) (l:List M):0≤completeRadius d ρ x y l := by
  unfold completeRadius
  apply add_nonneg (hd x y)
  apply List.sum_nonneg
  intro a ha
  obtain ⟨m,_,rfl⟩:=List.mem_map.mp ha
  exact hρ x m

theorem completeRadius_mul (d:X→X→ℝ) (ρ:X→M→ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (ht:∀ x y z,d x z≤d x y+d y z)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m)
    (x y z:X) (e f:List M) (hf:f.length≤2) :
    completeRadius d ρ x z (e++f)≤3*completeRadius d ρ x y e+completeRadius d ρ y z f := by
  have hs:=mark_shift_sum d ρ hρ x y f
  have hfn : (f.length:ℝ)≤2 := by exact_mod_cast hf
  have hMul:=mul_le_mul_of_nonneg_right hfn (hd x y)
  have he : 0≤(e.map (ρ x)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨m,_,rfl⟩:=List.mem_map.mp ha
    exact hρ0 x m
  simp only [completeRadius,List.map_append,List.sum_append]
  linarith [ht x y z,hs,hMul,he]

theorem true_anchor_radius (d:X→X→ℝ) (loc:M→X) (p:M→ℝ)
    (ht:∀ x y z,d x z≤d x y+d y z) :
    ∀ x y m,d x (loc m)+p m≤d x y+(d y (loc m)+p m) := by
  intro x y m
  linarith [ht x y (loc m)]

end XuGap.ActualStationaryCompleteRadius948
end

#print axioms XuGap.ActualStationaryCompleteRadius948.completeRadius_nonneg
#print axioms XuGap.ActualStationaryCompleteRadius948.mark_shift_sum
#print axioms XuGap.ActualStationaryCompleteRadius948.completeRadius_mul
#print axioms XuGap.ActualStationaryCompleteRadius948.true_anchor_radius
