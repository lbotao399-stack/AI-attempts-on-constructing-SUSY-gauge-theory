import ActualOldOrdinaryVariableColumnAliasLivePhase432
import ActualOldOrdinaryAliasCellDFT432
/-! Literal original variable ordinary box column formula port: m
ordered centered draw tuples, complete live residue divisibility and
actual integer parent quotient. The DFT is exactly (√L)^−1 h_L(q)^m.
The old B7 importer ActualFirstVariableSameXBank432 is absent in the
current tree; no byte-defeq claim about that missing module. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryVariableColumnLiteral432(L m:ℕ)(p:HistMomentum)(r:HistAlias L):ℂ:=
  (((L:ℝ)*Real.sqrt L:ℝ):ℂ)/(L:ℂ)^(4*m)*
  ∑d:ActualFirstVariableOffsetChoice L m,
    if ∀i:Fin 4,(L:ℤ)∣actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i then
      Complex.exp (Complex.I*∑i:Fin 4,p i*
        (((actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i)/(L:ℤ):ℤ):ℂ))
    else 0

theorem actualOldOrdinaryVariableTupleFourier432(L m:ℕ)(hL:0<L)(q:HistMomentum):
    (∑d:ActualFirstVariableOffsetChoice L m,
      Complex.exp (Complex.I*∑i:Fin 4,q i*(actualFirstVariableOffset L m d i:ℂ)))=
      (L:ℂ)^(4*m)*histBox L q^m:=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  let A:=fun i:Fin 4=>∑j:Fin L,Complex.exp
      (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i)
  have hprod(d:ActualFirstVariableOffsetChoice L m):
      Complex.exp (Complex.I*∑i:Fin 4,q i*(actualFirstVariableOffset L m d i:ℂ))=
      ∏j:Fin m,∏i:Fin 4,Complex.exp
        (Complex.I*(((d j i).val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i):=by
    simp_rw [←Complex.exp_sum]
    congr 1
    unfold actualFirstVariableOffset
    simp only [Int.cast_sum,Int.cast_sub,Int.cast_natCast]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro i _
    ring
  simp_rw [hprod]
  change (∑d:Fin m→(Fin 4→Fin L),∏j:Fin m,∏i:Fin 4,Complex.exp
      (Complex.I*(((d j i).val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i))=_
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset (Finset.univ:Finset (Fin 4→Fin L))
    (fun (_:Fin m) e=>∏i:Fin 4,Complex.exp (Complex.I*(((e i).val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i))]
  have hf:(∑e:Fin 4→Fin L,∏i:Fin 4,Complex.exp
        (Complex.I*(((e i).val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i))=∏i:Fin 4,A i:=by
    rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset (Finset.univ:Finset (Fin L))
      (fun i:Fin 4=>fun e:Fin L=>Complex.exp (Complex.I*((e.val:ℂ)-(((L-1)/2:ℕ):ℂ))*q i))]
  simp_rw [hf]
  have hA:(∏i:Fin 4,A i)=(L:ℂ)^4*histBox L q:=by
    unfold histBox
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change _=(L:ℂ)^4*((∏i:Fin 4,A i)/(L:ℂ)^4)
    field_simp [hLc]
  simp [hA,mul_pow,←pow_mul]

theorem actualOldOrdinaryVariableColumnAliasExact432(L m:ℕ)(hL:0<L)[NeZero L]
    (p:HistMomentum)(l:HistAlias L):
    (∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
      actualOldOrdinaryVariableColumnLiteral432 L m p r)/(L:ℂ)^2=
      ((Real.sqrt (L:ℝ):ℝ):ℂ)⁻¹*histBox L (histAliasMomentum L p l)^m:=by
  classical
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hs:((Real.sqrt (L:ℝ):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hLr).ne'
  let c:ℂ:=(((L:ℝ)*Real.sqrt L:ℝ):ℂ)/(L:ℂ)^(4*m)
  have hLive(d:ActualFirstVariableOffsetChoice L m):
      (∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
        (if ∀i:Fin 4,(L:ℤ)∣actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i then
          Complex.exp (Complex.I*∑i:Fin 4,p i*
            (((actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i)/(L:ℤ):ℤ):ℂ))
        else 0))=Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*(actualFirstVariableOffset L m d i:ℂ)):=by
    rw [Finset.sum_eq_single (actualOldOrdinaryVariableLiveResidue432 L m d)]
    · rw [if_pos ((actualOldOrdinaryVariableLiveResidueExact432 L m d _).mpr rfl),
        ←actualOldOrdinaryAliasPhaseExisting432 L p l _]
      exact actualOldOrdinaryVariableLiveAliasPhase432 L m hL p l _ d
        ((actualOldOrdinaryVariableLiveResidueExact432 L m d _).mpr rfl)
    · intro r _ hr
      rw [if_neg (fun h=>hr ((actualOldOrdinaryVariableLiveResidueExact432 L m d r).mp h)),mul_zero]
    · simp
  have hsum:(∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
      actualOldOrdinaryVariableColumnLiteral432 L m p r)=
      c*(∑d:ActualFirstVariableOffsetChoice L m,Complex.exp
        (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*(actualFirstVariableOffset L m d i:ℂ))) :=by
    let W:=fun (r:HistAlias L)(d:ActualFirstVariableOffsetChoice L m)=>
      if ∀i:Fin 4,(L:ℤ)∣actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i then
        Complex.exp (Complex.I*∑i:Fin 4,p i*
          (((actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i)/(L:ℤ):ℤ):ℂ))
      else 0
    change (∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*(c*(∑d,W r d)))=_
    calc
      _=∑r:HistAlias L,c*(∑d,(actualAliasPhysicalPhase432 L p l r)⁻¹*W r d):=by
        apply Finset.sum_congr rfl;intro r _
        rw [←Finset.mul_sum]
        ring
      _=c*(∑r:HistAlias L,∑d,(actualAliasPhysicalPhase432 L p l r)⁻¹*W r d):=by
        rw [Finset.mul_sum]
      _=c*(∑d:ActualFirstVariableOffsetChoice L m,∑r:HistAlias L,
        (actualAliasPhysicalPhase432 L p l r)⁻¹*W r d):=by rw [Finset.sum_comm]
      _=_:=by dsimp [W];simp_rw [hLive]
  rw [hsum,actualOldOrdinaryVariableTupleFourier432 L m hL]
  dsimp [c]
  push_cast
  field_simp [hLc,hs]
  have hsq:((Real.sqrt (L:ℝ):ℝ):ℂ)^2=(L:ℂ):=by exact_mod_cast Real.sq_sqrt hLr.le
  rw [←hsq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableTupleFourier432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableColumnAliasExact432
