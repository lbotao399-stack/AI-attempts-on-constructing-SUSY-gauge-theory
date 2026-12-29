import XuGap.ActualRepairInstructionCycleWeight948
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! A concrete positive original cyclic deletion roster at every
admissible cycle length: 0 followed by an alternating nonzero two-colour
tail. Delete position one to obtain the previous such cycle. This does
not assume all proper cycles have positive insertion weight. -/
noncomputable section
namespace XuGap.ActualRepairInstructionCyclePositive948
open scoped BigOperators
open ActualRepairInstructionCycleWeight948

def alt : ℕ→Fin 4→Fin 4→List (Fin 4)
  | 0,a,_ => [a]
  | n+1,a,b => a::alt n b a

theorem alt_length (n:ℕ)(a b:Fin 4):(alt n a b).length=n+1:=by
  induction n generalizing a b with
  | zero=>rfl
  | succ n ih=>simp [alt,ih,Nat.add_assoc]

theorem alt_starts (n:ℕ)(a b:Fin 4):∃ l,alt n a b=a::l:=by
  cases n with
  | zero=>exact ⟨[],rfl⟩
  | succ n=>exact ⟨alt n b a,rfl⟩

theorem alt_open (n:ℕ)(a b:Fin 4)(hab:a≠b):openProper (alt n a b)=true:=by
  induction n generalizing a b with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨l,hl⟩:=alt_starts n b a
    rw [alt,hl,openProper,←hl,ih b a hab.symm]
    simp [hab]

theorem alt_last (n:ℕ)(a b:Fin 4):
    (alt n a b).getLast?=some a ∨ (alt n a b).getLast?=some b:=by
  induction n generalizing a b with
  | zero=>exact Or.inl rfl
  | succ n ih=>
    obtain ⟨l,hl⟩:=alt_starts n b a
    rw [alt,hl,List.getLast?_cons_cons,←hl]
    exact (ih b a).symm

theorem alt_cyclic (n:ℕ)(a b:Fin 4)(ha:a≠0)(hb:b≠0)(hab:a≠b):
    cyclicProper (0::alt n a b)=true:=by
  obtain ⟨l,hl⟩:=alt_starts n a b
  have hO:openProper (0::alt n a b)=true:=by
    rw [hl,openProper,←hl,alt_open n a b hab]
    simp [Ne.symm ha]
  have hL:(0::alt n a b).getLast?=some a ∨ (0::alt n a b).getLast?=some b:=by
    rw [hl,List.getLast?_cons_cons,←hl]
    exact alt_last n a b
  unfold cyclicProper
  rcases hL with h|h
  · rw [List.head?_cons,h,hO]
    simp [Ne.symm ha]
  · rw [List.head?_cons,h,hO]
    simp [Ne.symm hb]

theorem alt_positive (n:ℕ)(a b:Fin 4)(ha:a≠0)(hb:b≠0)(hab:a≠b):
    0<cyclicWeightFuel (n+2) (0::alt n a b):=by
  induction n generalizing a b with
  | zero=>
    rw [show 0+2=1+1 by omega,cyclicWeightFuel,alt_cyclic 0 a b ha hb hab]
    simp [alt]
  | succ n ih=>
    have hlen:(0::alt (n+1) a b).length=n+3:=by
      simp [alt_length,Nat.add_assoc]
    rw [show n+1+2=(n+2)+1 by omega,cyclicWeightFuel,
      alt_cyclic (n+1) a b ha hb hab]
    simp only [Bool.not_true,if_false,hlen,show n+3≠2 by omega]
    have hs:1∈Finset.range (n+3):=Finset.mem_range.mpr (by omega)
    have hterm:cyclicWeightFuel (n+2) ((0::alt (n+1) a b).eraseIdx 1)=
        cyclicWeightFuel (n+2) (0::alt n b a):=rfl
    have hh:(0:ℕ)<cyclicWeightFuel (n+2) ((0::alt (n+1) a b).eraseIdx 1):=by
      rw [hterm]
      exact ih b a hb ha hab.symm
    change 0<∑ i∈Finset.range (n+3),
      cyclicWeightFuel (n+2) ((0::alt (n+1) a b).eraseIdx i)
    exact hh.trans_le (Finset.single_le_sum
      (f:=fun i=>cyclicWeightFuel (n+2) ((0::alt (n+1) a b).eraseIdx i))
      (fun i _=>Nat.zero_le _) hs)

theorem positive_word (n:ℕ):
    ∃ w:List (Fin 4),w.length=n+2 ∧ 0<cyclicWeight w:=by
  let w:List (Fin 4):=0::alt n 1 2
  have hlen:w.length=n+2:=by simp [w,alt_length,Nat.add_assoc]
  refine ⟨w,hlen,?_⟩
  unfold cyclicWeight
  rw [hlen]
  exact alt_positive n 1 2 (by decide) (by decide) (by decide)

theorem cycle_total_positive (n:ℕ)(hn:2≤n):0<cycleTotal n:=by
  obtain ⟨w,hlen,hpos⟩:=positive_word (n-2)
  have hW:w.length=n:=by omega
  rw [←hW]
  have hval:0<cycleWeight w.length w.get:=by
    unfold cycleWeight
    rw [List.ofFn_get]
    exact_mod_cast hpos
  unfold cycleTotal
  exact hval.trans_le (Finset.single_le_sum
    (fun k _=>cycle_weight_nonnegative w.length k) (Finset.mem_univ w.get))

end XuGap.ActualRepairInstructionCyclePositive948
end
#print axioms XuGap.ActualRepairInstructionCyclePositive948.positive_word
#print axioms XuGap.ActualRepairInstructionCyclePositive948.cycle_total_positive
