import Step05ActualNativeActualDirectFineModePair432

/-! Exact finite mode superposition of the actual signed physical
J row; use the existing full periodized old native J row on the
same field, with no numerical replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeSignedComplexPotentialFiniteSum432{I:Type}[Fintype I]
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (A:I→Link N.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):
    rawTopNativeSignedComplexPotential432 cut center h (fun e c=>∑i:I,A i e c) e c=
      ∑i:I,rawTopNativeSignedComplexPotential432 cut center h (A i) e c:=by
  unfold rawTopNativeSignedComplexPotential432
  by_cases hb:h.2 e.2 <;> simp [hb,Finset.sum_neg_distrib]

theorem rawTopNativeSignedJPhysicalRowFiniteSum432{I:Type}[Fintype I]
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (A:I→Link N.val→Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3)(t:Fin 2):
    rawTopNativeSignedJPhysicalRow432 steps row cut center h (fun e c=>∑i:I,A i e c) e t=
      ∑i:I,rawTopNativeSignedJPhysicalRow432 steps row cut center h (A i) e t:=by
  unfold rawTopNativeSignedJPhysicalRow432
  have he:(fun (x:Site N.val) (j:Fin 4×Fin 3)=>rawTopNativeSignedComplexPotential432 cut center h
      (fun e c=>∑i:I,A i e c) (x,j.1) j.2)=
    fun (x:Site N.val) (j:Fin 4×Fin 3)=>∑i:I,rawTopNativeSignedComplexPotential432 cut center h (A i) (x,j.1) j.2:=by
    funext x j
    exact rawTopNativeSignedComplexPotentialFiniteSum432 cut center h A _ _
  rw [he]
  have hc:actualOldNativeComplexCurl432 (N:=N) (fun x j=>∑i:I,rawTopNativeSignedComplexPotential432 cut center h (A i) (x,j.1) j.2)=
      fun f=>∑i:I,actualOldNativeComplexCurl432
        (fun x j=>rawTopNativeSignedComplexPotential432 cut center h (A i) (x,j.1) j.2) f:=by
    funext f
    exact actualOldNativeCurlFiniteSum432 _ f
  rw [hc,actualOldNativeFlatJCurvatureFiniteSum432]

theorem rawTopNativeFinePairComplexFiniteSum432{I K:Type}[Fintype I][Fintype K]
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)
    (A:I→Link N.val→Fin 3→ℂ)(B:K→Link N.val→Fin 3→ℂ):
    rawTopNativeFinePairComplex432 steps row cut center (fun e c=>∑i:I,A i e c)
      (fun e c=>∑j:K,B j e c)=
      ∑i:I,∑j:K,rawTopNativeFinePairComplex432 steps row cut center (A i) (B j):=by
  unfold rawTopNativeFinePairComplex432
  simp_rw [←Finset.mul_sum]
  apply congrArg (fun s:ℂ=>(Fintype.card RawTopOrdinarySignedChannel432:ℂ)⁻¹*s)
  simp_rw [rawTopNativeSignedJPhysicalRowFiniteSum432,star_sum,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin 3×HistTwo×Fin 2))) (t:=(Finset.univ:Finset I)),
    Finset.sum_comm (s:=(Finset.univ:Finset (Site N.val))) (t:=(Finset.univ:Finset I)),
    Finset.sum_comm (s:=(Finset.univ:Finset RawTopOrdinarySignedChannel432)) (t:=(Finset.univ:Finset I)),
    Finset.sum_comm (s:=(Finset.univ:Finset (Fin 3×HistTwo×Fin 2))) (t:=(Finset.univ:Finset K)),
    Finset.sum_comm (s:=(Finset.univ:Finset (Site N.val))) (t:=(Finset.univ:Finset K)),
    Finset.sum_comm (s:=(Finset.univ:Finset RawTopOrdinarySignedChannel432)) (t:=(Finset.univ:Finset K))]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinePairComplexFiniteSum432
