import ActualExplicitRareRoleVariantsJan02
import ActualOldInheritedChosenBasisProvenance432
import Mathlib.Tactic

/-! Exact selected ordered provenance multilinearity and finite
rare representative mass grouping by distinct physical event set.
The actual joint Gaussian tilt is used only after this positive
grouping. Source-only native. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark Role:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

/-- Each actual numbered old role contributes one linear coefficient
in the literal original chosen-basis provenance, including degree
zero. Collision/invalid provenance zero is not a counterexample. -/
theorem actualExplicitChosenProvenanceRoleScaleJan02(odd:Mark→Bool)
    (roles:List Role)(F:Role→Finset Mark→Ext)(scale:Role→ℂ)
    (I:Finset Mark)(cs:List(Finset Mark×Finset Mark))(A:Basis)(bs:List(Basis×Basis)):
    actualOldInheritedChosenProvenance432 odd
      (roles.map (fun i J=>scale i • F i J)) I cs A bs=
      (roles.map scale).prod*
        actualOldInheritedChosenProvenance432 odd (roles.map F) I cs A bs:=by
  induction roles generalizing I cs A bs with
  | nil=>simp
  | cons k rest ih=>
    cases cs with
    | nil=>cases bs <;> simp [actualOldInheritedChosenProvenance432]
    | cons ij cs=>
      cases bs with
      | nil=>simp [actualOldInheritedChosenProvenance432]
      | cons bc bs=>
        rcases ij with ⟨I0,J⟩
        rcases bc with ⟨B,C⟩
        by_cases h:Disjoint I0 J∧I0∪J=I
        · simp only [List.map_cons,List.prod_cons,actualOldInheritedChosenProvenance432,
            if_pos h,map_smul,smul_eq_mul,ih]
          ring
        · simp [actualOldInheritedChosenProvenance432,h]

end

section RareMass
/-- Exact recursive ordered rare term bank (the i-th term is
(1-a_i) times all earlier a_j). -/
def actualExplicitRareTermsJan02 : List ℝ→List ℝ
  | []=>[]
  | x::xs=>(1-x)::(actualExplicitRareTermsJan02 xs).map (fun y=>x*y)

theorem actualExplicitRareTermsSumJan02(a:List ℝ):
    (actualExplicitRareTermsJan02 a).sum=1-a.prod:=by
  induction a with
  | nil=>simp [actualExplicitRareTermsJan02]
  | cons x xs ih=>
    simp only [actualExplicitRareTermsJan02,List.sum_cons,List.prod_cons,List.sum_map_mul_left,ih]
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

end RareMass
end Step17Source.Occupied.Marked
