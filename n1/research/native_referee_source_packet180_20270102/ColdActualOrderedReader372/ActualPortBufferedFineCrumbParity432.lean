import ActualBufferedSubst432
import YM.CF.Fock.Grade
/-! Original arbitrary Fine operator after literal flake -> pure
creation Sector of the SAME parity. The canonical crumb coefficient
is exactly zero on subset degree of opposite parity. This prevents
an odd reflection scalar from being attached per arbitrary word. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Reed Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortBufferedFineFlakeSector432(s t:Finset n){b:Bool}{A:FC n}(hA:Fine s t b A):
    Sector t b (twist (star (flake sᶜ)) A):=by
  induction hA with
  | empty=>rw [map_zero];exact Sector.zero _
  | one=>rw [map_one];exact Sector.one
  | seed i hi=>
    by_cases h:i∈s
    · rw [show (think s).term i=put i from if_pos h,←show drift sᶜ i=put i from if_neg (by simpa),flake_flip_p]
      exact Sector.up i hi
    · rw [show (think s).term i= -takeF i from if_neg h,map_neg,←show drift sᶜ i=takeF i from if_pos (mem_compl.mpr h),flake_flip_p]
      simpa using (Sector.up i hi).scale (-1)
  | grow h g ih ig=>rw [map_mul];exact ih.mul ig
  | add h g ih ig=>rw [map_add];exact ih.add ig
  | scale h c ih=>rw [twist_scalar];exact ih.scale c

theorem actualPortBufferedSectorCrumbParity432(s:Finset n){b:Bool}{A:FC n}(hA:Sector s b A)(t:Finset n)
    (ht:decide (t.card%2=1)≠b):crumb A t=0:=by
  have he:=Sector.grade_diag hA
  let U:UNI n:=phaseU (-1) (by simp)
  have hu:U.val=Matrix.diagonal fun _=> -1:=by
    change (-1:ℂ) • (1:Op n)=_
    ext i j
    by_cases h:i=j <;>simp [h]
  rw [twist_formula] at he
  change quant U.val*A*star (quant U.val)=(if b then (-1:ℂ) else 1) • A at he
  rw [←quant_star,show star U.val=U.val by rw [show U.val=(-1:ℂ) • 1 from rfl,star_smul];simp,hu,quant_diag] at he
  have hh:=Matrix.ext_iff.mpr he t (∅:Finset n)
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  simp only [prod_const,Finset.card_empty,pow_zero,one_mul,mul_one,Matrix.smul_apply] at hh
  have hpar:(-1:ℂ)^t.card=if decide (t.card%2=1) then -1 else 1:=by
    rcases Nat.mod_two_eq_zero_or_one t.card with h|h
    · have hh:Even t.card:=Nat.even_iff.mpr h
      simp [h,hh.neg_one_pow]
    · have hh:Odd t.card:=Nat.odd_iff.mpr h
      simp [h,hh.neg_one_pow]
  rw [hpar] at hh
  unfold crumb
  cases b with
  | false=>
    have hp:decide (t.card%2=1)=true:=by cases h:decide (t.card%2=1);exact False.elim (ht h);rfl
    rw [hp] at hh
    simp only [if_true,Bool.false_eq_true,if_false,neg_mul,one_mul,one_smul] at hh
    exact add_self_eq_zero.mp (by linear_combination -hh)
  | true=>
    have hp:decide (t.card%2=1)=false:=by cases h:decide (t.card%2=1);rfl;exact False.elim (ht h)
    rw [hp] at hh
    simp only [Bool.false_eq_true,if_false,if_true,one_mul,one_smul] at hh
    exact add_self_eq_zero.mp (by linear_combination hh)
theorem actualPortBufferedFineCrumbParity432(s t:Finset n){b:Bool}{A:FC n}(hA:Fine s t b A)(v:Finset n)
    (hv:decide (v.card%2=1)≠b):crumb (twist (star (flake sᶜ)) A) v=0:=
  actualPortBufferedSectorCrumbParity432 t (actualPortBufferedFineFlakeSector432 s t hA) v hv
end
end Paper
#print axioms Paper.actualPortBufferedFineFlakeSector432
#print axioms Paper.actualPortBufferedSectorCrumbParity432
#print axioms Paper.actualPortBufferedFineCrumbParity432
