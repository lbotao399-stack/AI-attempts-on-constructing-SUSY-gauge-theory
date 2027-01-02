import ActualExplicitChosenPriorRegroupJan02
import ActualExplicitSelectedRecordExteriorSignJan02

/-! A literal selected output word has exactly one possible
allocation on disjoint physical component slot sets, including
the cases of repeated output slots and zero words. This is the
actual original canonical output coefficient, not a formal scalar
product without exterior signs. Source-only candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851
open XuGap.ActualCanonicalOpenWord851 XuGap.ActualExteriorCoefficientRead851
open CliffordAlgebra
variable {O:Type*}[LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)
local notation "basis" => actualOutputBasis (O:=O)
local notation "coef" => actualOutputCoefficient (O:=O)
local notation "word" => openProduct (signedBasis O)

/-- Output basis product has no coefficient away from its
unique possible union basis, including the collision/zero case. -/
theorem actualSelectedBasisProductOutsideUnionJan02(A B U:Finset O)
    (h:A∪B≠U):
    coef U (basis A*basis B)=0:=by
  rw [actualExplicitCanonicalBasisUnionRayJan02 A B (A∪B) rfl,map_smul]
  simp [actualOutputCoefficient,h]

/-- Two canonical monomial supports in disjoint actual physical
component sets. No assumption about the numerical coefficients. -/
theorem actualSelectedBasisProductUniqueAllocationJan02(A B S T U:Finset O)
    (hA:A⊆S)(hB:B⊆T)(hST:Disjoint S T):
    coef U (basis A*basis B)=
      coef (U∩S) (basis A)*coef (U∩T) (basis B)*
      coef U (basis (U∩S)*basis (U∩T)):=by
  classical
  by_cases h:A∪B=U
  · have ha:A=U∩S:=by
      ext x
      rw [←h,Finset.mem_inter,Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inl hx,hA hx⟩
      · rintro ⟨hx,hs⟩
        rcases hx with hx|hx
        · exact hx
        · exact False.elim (Finset.disjoint_left.mp hST hs (hB hx))
    have hb:B=U∩T:=by
      ext x
      rw [←h,Finset.mem_inter,Finset.mem_union]
      constructor
      · intro hx; exact ⟨Or.inr hx,hB hx⟩
      · rintro ⟨hx,ht⟩
        rcases hx with hx|hx
        · exact False.elim (Finset.disjoint_left.mp hST (hA hx) ht)
        · exact hx
    rw [←ha,←hb]
    simp [actualOutputCoefficient]
  · rw [actualSelectedBasisProductOutsideUnionJan02 A B U h]
    by_cases ha:A=U∩S
    · by_cases hb:B=U∩T
      · rw [←ha,←hb,actualSelectedBasisProductOutsideUnionJan02 A B U h]
        simp
      · simp [actualOutputCoefficient,hb]
    · simp [actualOutputCoefficient,ha]

/-- The original exact canonical word theorem yields either
zero or its true scalar times its canonical basis, without
dividing by a coefficient. The basis remains inside the
original word's declared support. -/
theorem actualSelectedWordSupportedRayJan02(w:List O)(S:Finset O)
    (hs:∀i∈w,i∈S):
    ∃B:Finset O,∃c:ℂ,B⊆S∧word w=c • basis B:=by
  classical
  rw [←actualCanonicalOpenExact (signedBasis O) w]
  cases h:actualCanonicalOpen w with
  | none=>exact ⟨∅,0,by simp,by simp [evalOpen]⟩
  | some u=>
    rcases u with ⟨c,l⟩
    have hl:=actualCanonicalOpenData w c l h
    refine ⟨l.toFinset,c,?_,?_⟩
    · intro i hi
      exact hs i (hl.2.1.mem_iff.mp (List.mem_toFinset.mp hi))
    · rw [evalOpen,←actualSortedOpenBasis l hl.2.2]

/-- Exact selected output coefficient of the literal product
of two component words. The shuffle is the actual canonical
basis coefficient, and not an arbitrary sign. This theorem
allows collisions and zero component factors. -/
theorem actualSelectedWordOutputUniqueAllocationJan02(a b:List O)(S T U:Finset O)
    (ha:∀i∈a,i∈S)(hb:∀i∈b,i∈T)(hST:Disjoint S T):
    coef U (word a*word b)=
      coef (U∩S) (word a)*coef (U∩T) (word b)*
      coef U (basis (U∩S)*basis (U∩T)):=by
  obtain ⟨A,x,hA,ha0⟩:=actualSelectedWordSupportedRayJan02 a S ha
  obtain ⟨B,y,hB,hb0⟩:=actualSelectedWordSupportedRayJan02 b T hb
  rw [ha0,hb0,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,map_smul,map_smul,
    actualSelectedBasisProductUniqueAllocationJan02 A B S T U hA hB hST]
  simp only [smul_eq_mul]
  ring

/-- The same unique allocation for full actual exterior
symbols (e.g. a CAR word after its internal contractions).
Only actual canonical basis support is assumed: no assumption
of a single monomial and no restriction on the numerical
coefficient cancellations. -/
theorem actualSelectedExteriorOutputUniqueAllocationJan02(a b:Ext)(S T U:Finset O)
    (ha:∀A:Finset O,coef A a≠0→A⊆S)
    (hb:∀B:Finset O,coef B b≠0→B⊆T)(hST:Disjoint S T):
    coef U (a*b)=coef (U∩S) a*coef (U∩T) b*
      coef U (basis (U∩S)*basis (U∩T)):=by
  classical
  have expand (v:Ext):v=∑ A:Finset O,coef A v • basis A:=by
    exact (basis.sum_repr v).symm
  have hA:∑ A:Finset O,coef A a*coef (U∩S) (basis A)=coef (U∩S) a:=by
    calc
      _=coef (U∩S) (∑ A:Finset O,coef A a • basis A):=by
        simp only [map_sum,map_smul,smul_eq_mul]
      _=_:=congrArg (coef (U∩S)) (expand a).symm
  have hB:∑ B:Finset O,coef B b*coef (U∩T) (basis B)=coef (U∩T) b:=by
    calc
      _=coef (U∩T) (∑ B:Finset O,coef B b • basis B):=by
        simp only [map_sum,map_smul,smul_eq_mul]
      _=_:=congrArg (coef (U∩T)) (expand b).symm
  calc
    _=∑ A:Finset O,∑ B:Finset O,coef A a*coef B b*coef U (basis A*basis B):=by
      conv_lhs => rw [expand a,expand b]
      simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,
        smul_smul,map_smul,smul_eq_mul]
    _=∑ A:Finset O,∑ B:Finset O,
        (coef A a*coef (U∩S) (basis A))*(coef B b*coef (U∩T) (basis B))*
          coef U (basis (U∩S)*basis (U∩T)):=by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      by_cases h0:coef A a=0
      · simp [h0]
      by_cases h1:coef B b=0
      · simp [h1]
      rw [actualSelectedBasisProductUniqueAllocationJan02 A B S T U (ha A h0) (hb B h1) hST]
      ring
    _=_:=by rw [←hA,←hB]; simp only [Finset.sum_mul,Finset.mul_sum]

end Step17Source.Occupied.Marked
