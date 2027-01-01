import Step05ActualComparisonOrthogonalWholeSymbol432

/-! Exact original RawComparisonGroup944 sign, transferred to the
whole comparison Clifford words rather than only their operator read. -/
noncomputable section
namespace XuGap.MagneticFock947
variable {n:ℕ}
abbrev RawComparisonSlot944 (n:ℕ):Type:=Fin n×Bool

def originalRawGroupSign944 (i:Fin n):List (RawComparisonSlot944 n)→ℂ
 | []=>1
 | z::l=> if z.1=i then originalRawGroupSign944 i l
   else originalRawGroupSign944 i l * (-1:ℂ) ^ (l.filter (fun w=>w.1==i)).length

variable {V:Type*} [AddCommGroup V] [Module ℂ V]
open CliffordAlgebra Step17Source.Occupied.HardTwo

def actualComparisonModeWord432 (Q:QuadraticForm ℂ V)(v:RawComparisonSlot944 n→V)
    (l:List (RawComparisonSlot944 n)):CliffordAlgebra Q :=
  actualComparisonCliffordVectorWord432 Q (l.map v)

theorem actualComparisonModeWordCons432 (Q:QuadraticForm ℂ V)
    (v:RawComparisonSlot944 n→V)(z:RawComparisonSlot944 n)(l:List (RawComparisonSlot944 n)):
    actualComparisonModeWord432 Q v (z::l)=
      CliffordAlgebra.ι Q (v z)*actualComparisonModeWord432 Q v l :=rfl

theorem actualComparisonModeCross432 (Q:QuadraticForm ℂ V)
    (v:RawComparisonSlot944 n→V)
    (hAnti:∀ z w,z.1≠w.1→
      CliffordAlgebra.ι Q (v z)*CliffordAlgebra.ι Q (v w)=
        -(CliffordAlgebra.ι Q (v w)*CliffordAlgebra.ι Q (v z)))
    (z:RawComparisonSlot944 n)(l:List (RawComparisonSlot944 n))
    (h:∀ w∈l,z.1≠w.1):
    CliffordAlgebra.ι Q (v z)*actualComparisonModeWord432 Q v l=
      ((-1:ℂ)^l.length) • (actualComparisonModeWord432 Q v l*CliffordAlgebra.ι Q (v z)):=by
  induction l with
  | nil=>simp [actualComparisonModeWord432,actualComparisonCliffordVectorWord432]
  | cons w l ih=>
    have ht:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    simp only [actualComparisonModeWordCons432,List.length_cons,pow_succ]
    rw [←mul_assoc,hAnti z w (h w (by simp)),neg_mul,mul_assoc,ht,mul_smul_comm,
      mul_smul,neg_one_smul]
    simp [mul_assoc]

theorem actualComparisonStableModeGrouping432 (Q:QuadraticForm ℂ V)
    (v:RawComparisonSlot944 n→V)
    (hAnti:∀ z w,z.1≠w.1→
      CliffordAlgebra.ι Q (v z)*CliffordAlgebra.ι Q (v w)=
        -(CliffordAlgebra.ι Q (v w)*CliffordAlgebra.ι Q (v z)))
    (i:Fin n)(l:List (RawComparisonSlot944 n)):
    actualComparisonModeWord432 Q v l=originalRawGroupSign944 i l •
      (actualComparisonModeWord432 Q v (l.filter (fun z=>z.1==i))*
        actualComparisonModeWord432 Q v (l.filter (fun z=>!(z.1==i)))):=by
  induction l with
  | nil=>simp [actualComparisonModeWord432,actualComparisonCliffordVectorWord432,originalRawGroupSign944]
  | cons z l ih=>
    by_cases hi:z.1=i
    · simp [actualComparisonModeWordCons432,originalRawGroupSign944,hi,ih,mul_assoc,mul_smul_comm]
    · have hz:∀ w∈l.filter (fun z=>z.1==i),z.1≠w.1:=by
        intro w hw e
        have hw':w.1=i:=by simpa using (List.mem_filter.mp hw).2
        exact hi (e.trans hw')
      have hc:=actualComparisonModeCross432 Q v hAnti z (l.filter (fun z=>z.1==i)) hz
      simp only [actualComparisonModeWordCons432,originalRawGroupSign944,hi,if_false]
      simp only [List.filter_cons,beq_iff_eq,hi,decide_false, Bool.false_eq_true,if_false,Bool.not_false,if_true,
        actualComparisonModeWordCons432,ih,mul_smul_comm]
      rw [←mul_assoc (CliffordAlgebra.ι Q (v z)),hc,smul_mul_assoc,smul_smul]
      simp [hi,actualComparisonModeWordCons432,mul_assoc]

end XuGap.MagneticFock947
#print axioms XuGap.MagneticFock947.actualComparisonModeCross432
#print axioms XuGap.MagneticFock947.actualComparisonStableModeGrouping432
