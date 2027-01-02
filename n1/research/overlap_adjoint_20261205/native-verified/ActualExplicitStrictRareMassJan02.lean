import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace ActualExplicitStrictRareMassJan02
open scoped BigOperators
noncomputable section
/-- Exact recursive ordered rare term bank (the i-th term is
(1-a_i) times all earlier a_j). -/
def actualExplicitRareTermsJan02 : List ℝ→List ℝ
  | []=>[]
  | x::xs=>(1-x)::(actualExplicitRareTermsJan02 xs).map (fun y=>x*y)

private theorem sumScaled (x:ℝ)(a:List ℝ):
    (a.map (fun y=>x*y)).sum=x*a.sum:=by
  induction a with
  | nil=>simp
  | cons y ys ih=>simp [ih,mul_add]

theorem actualExplicitRareTermsSumJan02(a:List ℝ):
    (actualExplicitRareTermsJan02 a).sum=1-a.prod:=by
  induction a with
  | nil=>simp [actualExplicitRareTermsJan02]
  | cons x xs ih=>
    simp only [actualExplicitRareTermsJan02,List.sum_cons,List.prod_cons,sumScaled,ih]
    ring

theorem actualExplicitRareTermsNonnegJan02(a:List ℝ)
    (h:∀x∈a,0≤x∧x≤1):∀v∈actualExplicitRareTermsJan02 a,0≤v:=by
  induction a with
  | nil=>simp [actualExplicitRareTermsJan02]
  | cons x xs ih=>
    intro v hv
    rw [actualExplicitRareTermsJan02,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact sub_nonneg.mpr (h x (by simp)).2
    · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hv
      exact mul_nonneg (h x (by simp)).1 (ih (fun t ht=>h t (by simp [ht])) y hy)

variable {A E:Type}[DecidableEq E]
variable (S:Finset A)(rep:A→Finset E)(weight:A→ℝ)
def actualExplicitRareEventMassJan02(T:Finset E):ℝ:=by
  classical
  exact ∑a∈S.filter (fun a=>rep a=T),weight a

theorem actualExplicitRareEventMassBoundJan02(T:Finset E)
    (hn:∀a∈S,0≤weight a)(ht:∑a∈S,weight a≤1):
    0≤actualExplicitRareEventMassJan02 S rep weight T∧
    actualExplicitRareEventMassJan02 S rep weight T≤1:=by
  classical
  unfold actualExplicitRareEventMassJan02
  refine ⟨Finset.sum_nonneg (fun a ha=>hn a (Finset.mem_filter.mp ha).1),?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a ha _=>hn a ha)).trans ht

/-- Group absolute representative mass by the SET of actual
physical links. If any event in the set fails the entire grouped
coefficient is zero; a repeated coordinate does not acquire an
independent probability. -/
theorem actualExplicitRareEventMassOutsideZeroJan02(T:Finset E)
    (event:E→Prop)
    (hsupport:∀a∈S,∀e∈rep a,¬event e→weight a=0)
    (e:E)(he:e∈T)(hf:¬event e):
    actualExplicitRareEventMassJan02 S rep weight T=0:=by
  classical
  unfold actualExplicitRareEventMassJan02
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ha,hrep⟩:=Finset.mem_filter.mp ha
  exact hsupport a ha e (by simpa [hrep] using he) hf


end
end ActualExplicitStrictRareMassJan02
#print axioms ActualExplicitStrictRareMassJan02.actualExplicitRareTermsSumJan02
#print axioms ActualExplicitStrictRareMassJan02.actualExplicitRareTermsNonnegJan02
#print axioms ActualExplicitStrictRareMassJan02.actualExplicitRareEventMassBoundJan02
#print axioms ActualExplicitStrictRareMassJan02.actualExplicitRareEventMassOutsideZeroJan02
