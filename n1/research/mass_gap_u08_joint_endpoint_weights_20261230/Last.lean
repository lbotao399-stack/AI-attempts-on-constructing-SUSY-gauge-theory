import Endpoint.Expand

/-! Altering the last contraction. The remaining relative signs are those of the original exterior ordering. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α σ : Type} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b b' : α × σ → α × σ → ℂ} {C : α × σ → F → F}
  {Y Z : List (α × σ) → F} {q : α × σ}

def differenceEdge (b b' : α × σ → α × σ → ℂ) : List (α × σ) → ℂ
  | [i,j] => b i j - b' i j
  | _ => 0

theorem short_cross {s : List (α × σ)} (hs : s.length ≤ 2)
    (h : ∀ v : List (α × σ), v.length < s.length → Z v = Y v) :
    cross b q s Z = cross b q s Y := by
  rcases s with _ | ⟨i, _ | ⟨j, _ | ⟨k,l⟩⟩⟩
  · rfl
  · simp only [cross,h [] (by simp)]
  · simp only [cross,h [i] (by simp),h [j] (by simp)]
  simp at hs

theorem cross_step (l s : List (α × σ)) (hs : s.length ≤ 2) (r : ℂ)
    (h : ∀ u i v, l = u ++ i::v → Z ((u ++ v) ++ s) =
      Y ((u ++ v) ++ s) - r • Y (u ++ v))
    (a : ∀ v : List (α × σ), v.length < s.length → Z (l ++ v) = Y (l ++ v)) :
    cross b q (l ++ s) Z = cross b q (l ++ s) Y - r • cross b q l Y := by
  induction l generalizing Y Z with
  | nil =>
    rw [List.nil_append,short_cross hs (by simpa using a),cross,smul_zero,sub_zero]
  | cons i l ih =>
    have d := ih (Z:=fun v => Z (i::v)) (Y:=fun v => Y (i::v))
      (fun u j v e => h (i::u) j v (by simp [e])) a
    have e : Z (l++s) = Y (l++s) - r • Y l := h [] i l rfl
    rw [List.cons_append,cross,cross,cross,d,e,smul_sub,smul_comm (b q i) r,smul_sub]
    abel

theorem mutual_base (a : expands b C Y) (c : expands b' C Z) (e : Z [] = Y [])
    (s : List (α × σ)) (h : s.length ≤ 2) :
    Z s = Y s - differenceEdge b b' s • Y [] := by
  unfold expands at a c
  rcases s with _ | ⟨i, _ | ⟨j, _ | ⟨k,l⟩⟩⟩
  · simpa [differenceEdge] using e
  · simp only [a,c,cross,e,differenceEdge,zero_smul,sub_zero]
  · simp only [a,c,cross,e,differenceEdge,sub_zero,sub_smul]
    abel
  simp at h

#print axioms Endpoint.differenceEdge
#print axioms Endpoint.short_cross
#print axioms Endpoint.cross_step
#print axioms Endpoint.mutual_base

end Endpoint
end
