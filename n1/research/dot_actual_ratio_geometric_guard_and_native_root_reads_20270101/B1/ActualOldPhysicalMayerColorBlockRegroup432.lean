import ActualOldMandatoryColorGroupedSelectedMove432

/-! Exact finite Mayer regrouping when a complete physical
scalar exponent block is mixed by a signed color action.
An individual exp(a_i)−1 is NOT generally invariant.
Regroup only all literal subsets of the same actual block
whose nonempty selections have exactly the same physical
support, eligibility, attached owner, and mark/branch read.
No grouping of distinct selected graph activities by fiat.
Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
noncomputable section
variable {L:Type}[DecidableEq L]

theorem actualOldFullMayerSubsetProduct432(S:Finset L)(v:L→ℂ):
    (∑T∈S.powerset,∏i∈T,v i)=∏i∈S,(1+v i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert a S ha ih=>
    rw [Finset.powerset_insert,Finset.sum_union,Finset.sum_image,Finset.prod_insert ha,←ih]
    · simp_rw [Finset.prod_insert (show ∀T∈S.powerset,a∉T from
        fun T hT h=>ha ((Finset.mem_powerset.mp hT) h))]
      rw [←Finset.mul_sum]
      ring
    · intro T hT U hU hEq
      have haT:a∉T:=fun hh=>ha ((Finset.mem_powerset.mp hT) hh)
      have haU:a∉U:=fun hh=>ha ((Finset.mem_powerset.mp hU) hh)
      ext x
      by_cases hx:x=a
      · subst x;simp [haT,haU]
      · have he:=congrArg (fun A:Finset L=>x∈A) hEq
        simpa [hx] using he
    · apply Finset.disjoint_left.mpr
      intro T hT hI
      obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hI
      exact ha ((Finset.mem_powerset.mp hT) (by simp))

def actualOldNonemptyMayerSubset432(S:Finset L)(v:L→ℂ):ℂ:=
  ∑T∈S.powerset.erase ∅,∏i∈T,v i

theorem actualOldNonemptyMayerSubsetEq432(S:Finset L)(v:L→ℂ):
    actualOldNonemptyMayerSubset432 S v=∏i∈S,(1+v i)-1:=by
  classical
  have he:(∅:Finset L)∈S.powerset:=Finset.mem_powerset.mpr (Finset.empty_subset _)
  have h:=Finset.sum_erase_add (f:=fun T:Finset L=>∏i∈T,v i) he
  rw [actualOldFullMayerSubsetProduct432 S v] at h
  simpa [actualOldNonemptyMayerSubset432,eq_sub_iff_add_eq] using h

theorem actualOldMayerNonemptyExpEq432(S:Finset L)(a:L→ℂ):
    actualOldNonemptyMayerSubset432 S (fun i=>Complex.exp(a i)-1)=
      Complex.exp(∑i∈S,a i)-1:=by
  rw [actualOldNonemptyMayerSubsetEq432]
  simp_rw [show ∀x:ℂ,1+(x-1)=x from fun x=>by ring]
  rw [Complex.exp_sum]

/-- Equality of the complete summed nonempty contribution
under actual proper scalar exponent transport. -/
theorem actualOldMayerProperMovedBlock432(S T:Finset L)(a b:L→ℂ)
    (h:∑i∈T,b i=∑i∈S,a i):
    actualOldNonemptyMayerSubset432 T (fun i=>Complex.exp(b i)-1)=
      actualOldNonemptyMayerSubset432 S (fun i=>Complex.exp(a i)-1):=by
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432,h]

theorem actualOldMayerAntiMovedBlock432(S T:Finset L)(a b:L→ℂ)
    (h:∑i∈T,b i=star(∑i∈S,a i)):
    actualOldNonemptyMayerSubset432 T (fun i=>Complex.exp(b i)-1)=
      star(actualOldNonemptyMayerSubset432 S (fun i=>Complex.exp(a i)-1)):=by
  rw [actualOldMayerNonemptyExpEq432,actualOldMayerNonemptyExpEq432,h]
  simp [←Complex.exp_conj,map_sub]

/-- Original every nonempty subset may be assigned the
same actual graph/outer observer multiplier only when
it has the exact same complete physical dependency
and selected branch. Then the sum can be taken before
the outer and second log; no independent profile. -/
theorem actualOldMayerSameSupportObserver432(S:Finset L)(v:L→ℂ)
    (F:Finset L→ℂ)(w:ℂ)(h:∀T∈S.powerset.erase ∅,F T=w):
    (∑T∈S.powerset.erase ∅,F T*(∏i∈T,v i))=
      w*actualOldNonemptyMayerSubset432 S v:=by
  rw [actualOldNonemptyMayerSubset432,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun T hT=>by rw [h T hT])

end
end XuGap.ActualGeneratedComponentIntegrated851
