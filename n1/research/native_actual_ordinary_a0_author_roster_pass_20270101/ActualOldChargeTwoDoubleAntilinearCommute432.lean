import OriginalActualPhysicalSpinFacts432
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Original physical charge-two reading sector (two same-
chirality alternating pairs, the actual four spin slots).
Rotation §1 has two distinct anti-linear symmetries: charge
conjugation preserves each pair line, improper exchanges.
Their true phases may vary with the fixed paired basis,
but the fixed same-basis exchange commutant is commutative.
The actual full selected reading symmetry receipts remain
as hypotheses. Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix
noncomputable section

/-- The actual two charge-two coordinates in Insertions (3):
the plus slots {0,1}, minus slots {2,3}. No neutral pair. -/
def actualOldChargeTwoPairSlots432 : Fin 2→Finset (Fin 4):=
  ![{0,1},{2,3}]

theorem actualOldChargeTwoPairSlotsInjective432:
    Function.Injective actualOldChargeTwoPairSlots432:=by
  decide

abbrev ActualOldChargeTwoMatrix432:=Matrix (Fin 2) (Fin 2) ℂ

def actualOldChargeTwoConjMatrix432(cplus cminus:ℂ):ActualOldChargeTwoMatrix432:=
  !![cplus,0; 0,cminus]

def actualOldChargeTwoImproperMatrix432(rplus rminus:ℂ):ActualOldChargeTwoMatrix432:=
  !![0,rminus; rplus,0]

/-- Their actual composition is now linear: improper after
charge conjugation, so the first anti-linear coefficients
pick up one complex conjugation. -/
def actualOldChargeTwoLinearExchange432(cplus cminus rplus rminus:ℂ):ActualOldChargeTwoMatrix432:=
  !![0,rminus*star cminus; rplus*star cplus,0]

/-- Literal anti-linear intertwiner under each original
symmetry. The entries c,r are phases of the SAME actual
paired spin frame on both histories. The source contract
is the complete selected coefficient symmetry, not only
a symmetry of a flat free projector. -/
theorem actualOldChargeTwoCompositionCommute432
    (M:ActualOldChargeTwoMatrix432)(cplus cminus rplus rminus:ℂ)
    (hC:M*actualOldChargeTwoConjMatrix432 cplus cminus=
      actualOldChargeTwoConjMatrix432 cplus cminus*(M.map star))
    (hR:M*actualOldChargeTwoImproperMatrix432 rplus rminus=
      actualOldChargeTwoImproperMatrix432 rplus rminus*(M.map star)):
    Commute M (actualOldChargeTwoLinearExchange432 cplus cminus rplus rminus):=by
  have hc(i j:Fin 2):M i j*(![cplus,cminus] j)=
      (![cplus,cminus] i)*star (M i j):=by
    have h:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B i j) hC
    fin_cases i <;> fin_cases j <;>
      simpa [actualOldChargeTwoConjMatrix432,Matrix.mul_apply,Fin.sum_univ_two] using h
  have hr00:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 0 0) hR
  have hr01:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 0 1) hR
  have hr10:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 1 0) hR
  have hr11:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 1 1) hR
  simp [actualOldChargeTwoImproperMatrix432,Matrix.mul_apply,Fin.sum_univ_two] at hr00 hr01 hr10 hr11
  have hc00:=congrArg star (hc 0 0)
  have hc01:=congrArg star (hc 0 1)
  have hc10:=congrArg star (hc 1 0)
  have hc11:=congrArg star (hc 1 1)
  simp [star_mul] at hc00 hc01 hc10 hc11
  change M*actualOldChargeTwoLinearExchange432 cplus cminus rplus rminus=
    actualOldChargeTwoLinearExchange432 cplus cminus rplus rminus*M
  ext i j
  fin_cases i <;> fin_cases j
  · simp [actualOldChargeTwoLinearExchange432,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination (star cplus)*hr00+rminus*hc10
  · simp [actualOldChargeTwoLinearExchange432,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination (star cminus)*hr01+rminus*hc11
  · simp [actualOldChargeTwoLinearExchange432,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination (star cplus)*hr10+rplus*hc00
  · simp [actualOldChargeTwoLinearExchange432,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination (star cminus)*hr11+rplus*hc01

/-- With nonzero off-diagonal entries, the linear exchange
centralizer consists of I and that same exchange. -/
theorem actualOldChargeTwoExchangeCentralizer432
    (M:ActualOldChargeTwoMatrix432)(a b:ℂ)(hb:b≠0)
    (h:Commute M (!![0,b;a,0]:ActualOldChargeTwoMatrix432)):
    M=M 0 0 • (1:ActualOldChargeTwoMatrix432)+(M 0 1/b) • !![0,b;a,0]:=by
  have h01:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 0 1) h.eq
  have h00:=congrArg (fun B:ActualOldChargeTwoMatrix432=>B 0 0) h.eq
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h01 h00
  have hd:M 0 0=M 1 1:=by
    apply mul_right_cancel₀ hb
    simpa [mul_comm] using h01
  have hoff:M 1 0=(M 0 1/b)*a:=by
    apply mul_right_cancel₀ hb
    calc
      M 1 0*b=M 0 1*a:=by simpa [mul_comm] using h00.symm
      _=((M 0 1/b)*a)*b:=by field_simp [hb] <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply,hd,hoff,div_mul_cancel₀ _ hb]

/-- Both physical histories have the SAME independent
anti-linear symmetries in the same reading frame, hence
their actual charge-two matrix entries commute. -/
theorem actualOldChargeTwoTwoHistoriesCommute432
    (M N:ActualOldChargeTwoMatrix432)(cplus cminus rplus rminus:ℂ)
    (hc:cminus≠0)(hr:rminus≠0)
    (hMC:M*actualOldChargeTwoConjMatrix432 cplus cminus=
      actualOldChargeTwoConjMatrix432 cplus cminus*(M.map star))
    (hMR:M*actualOldChargeTwoImproperMatrix432 rplus rminus=
      actualOldChargeTwoImproperMatrix432 rplus rminus*(M.map star))
    (hNC:N*actualOldChargeTwoConjMatrix432 cplus cminus=
      actualOldChargeTwoConjMatrix432 cplus cminus*(N.map star))
    (hNR:N*actualOldChargeTwoImproperMatrix432 rplus rminus=
      actualOldChargeTwoImproperMatrix432 rplus rminus*(N.map star)):
    Commute M N:=by
  let a:=rplus*star cplus
  let b:=rminus*star cminus
  have hb:b≠0:=mul_ne_zero hr (star_ne_zero.mpr hc)
  have hM:Commute M (!![0,b;a,0]:ActualOldChargeTwoMatrix432):=
    actualOldChargeTwoCompositionCommute432 M cplus cminus rplus rminus hMC hMR
  have hN:Commute N (!![0,b;a,0]:ActualOldChargeTwoMatrix432):=
    actualOldChargeTwoCompositionCommute432 N cplus cminus rplus rminus hNC hNR
  have hm:=actualOldChargeTwoExchangeCentralizer432 M a b hb hM
  have hn:=actualOldChargeTwoExchangeCentralizer432 N a b hb hN
  have hpoly(u v x y:ℂ):
      Commute (u • (1:ActualOldChargeTwoMatrix432)+v • !![0,b;a,0])
        (x • (1:ActualOldChargeTwoMatrix432)+y • !![0,b;a,0]):=by
    change _ * _ = _ * _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring
  exact (hm.symm ▸ hn.symm ▸ hpoly (M 0 0) (M 0 1/b) (N 0 0) (N 0 1/b))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldChargeTwoPairSlotsInjective432
#print axioms Step17Source.Occupied.Marked.actualOldChargeTwoCompositionCommute432
#print axioms Step17Source.Occupied.Marked.actualOldChargeTwoExchangeCentralizer432
#print axioms Step17Source.Occupied.Marked.actualOldChargeTwoTwoHistoriesCommute432
