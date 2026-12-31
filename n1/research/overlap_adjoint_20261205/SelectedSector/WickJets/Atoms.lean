import SignedRows.TableScale

/-! A single record reads exactly one channel from each occurrence. A receiving endpoint must supply a channel too. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

variable {S T : Type} [DecidableEq S]
    (r : S → T → ℂ) (i : S) (a b : ℝ) (x y : T → ℂ)

def product (r : S → T → ℂ) (l : List (S × T)) :=
  (l.map (fun u => r u.1 u.2)).prod

theorem missed (l : List (S × T)) (h : i ∉ l.map Prod.fst) :
    product (Function.update r i x) l = product r l := by
  refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
  rw [Function.update_of_ne (show t.1 ≠ i from
    fun e => h (List.mem_map.mpr ⟨t,ht,e⟩))]

theorem once (l : List (S × T)) (nd : (l.map Prod.fst).Nodup) (h : i ∈ l.map Prod.fst) :
    product (Function.update r i (a • x + b • y)) l =
      (a:ℂ) * product (Function.update r i x) l + (b:ℂ) * product (Function.update r i y) l := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,List.mem_cons] at h
    have step (v : T → ℂ) : product (Function.update r i v) (t :: l) =
        (Function.update r i v) t.1 t.2 * product (Function.update r i v) l := rfl
    rw [step,step,step]
    by_cases e : t.1 = i
    · have out := e ▸ nd.1
      rw [e,Function.update_self,Function.update_self,Function.update_self,
        missed _ _ _ _ out,missed _ _ _ _ out,missed _ _ _ _ out]
      simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
      ring
    · rw [Function.update_of_ne e,Function.update_of_ne e,Function.update_of_ne e,
        ih nd.2 (h.resolve_left (Ne.symm e))]
      ring

end
end XuGap.WickJets
#print axioms XuGap.WickJets.product
#print axioms XuGap.WickJets.missed
#print axioms XuGap.WickJets.once
