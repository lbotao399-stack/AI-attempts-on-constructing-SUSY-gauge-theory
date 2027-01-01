import ChargeLimit.BLMesh

/-! Connectivity by decreasing the sum of the integer coordinates. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I]

def height (k : Key I n) := ∑ i, (k i).val

lemma decreases (ok : (box I n).live i k) : height k < height (step i k) := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · by_cases e : j = i
    · subst j
      rw [val_step ok]
      omega
    rw [step_ne e]
  · rw [val_step ok]
    omega

omit [Fintype I] in
lemma bottom (k : Key I n) (hk : ∀ i, ¬0 < (k i).val) : k = 0 := by
  funext i
  apply ZMod.val_injective
  have he := hk i
  rw [Pi.zero_apply,ZMod.val_zero]
  omega

theorem connected (I : Type) [Fintype I] (n : ℕ+) : (box I n).Connected := by
  intro f h
  refine ⟨f 0,fun k => ?_⟩
  induction k using WellFounded.induction (measure (height (I:=I) (n:=n))).wf with
  | h k ih =>
    by_cases he : ∀ i, ¬ 0 < (k i).val
    · rw [bottom k he]
    push Not at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨l,el,hl,_⟩ := unstep i k hi
    have ha : height l < height k := el ▸ decreases hl
    have hh := h i l
    rw [Grid.D,if_pos hl,sub_eq_zero] at hh
    exact (congrArg f el.symm).trans (hh.trans (ih _ ha))

end ChargeLimit.Brascamp.Mesh
