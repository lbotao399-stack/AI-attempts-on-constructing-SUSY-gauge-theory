import YM.CF.Fock.PfMinor
/-! Entrywise conjugation of the actual native ordered Pfaffian minor,
proved by the literal `pf_spread` and real parity. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 500000

theorem actualPortPfCc432(A:Op n)(hA:Aᵀ= -A)(s:Finset n):pf (cc A) s=star (pf A s):=by
  classical
  have hcc:(cc A)ᵀ= -(cc A):=by
    ext i j
    rw [transpose_apply,cc_apply,neg_apply,cc_apply,skew_swap A hA i j,star_neg]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he:s.Nonempty
    · obtain ⟨i,hi⟩:=he
      have hstar:=congrArg star (pf_spread A hA s i hi)
      simp only [star_mul',star_sum,parity_star] at hstar
      have h:=pf_spread (cc A) hcc s i hi
      have hh:parity i s*pf (cc A) s=parity i s*star (pf A s):=by
        rw [h,hstar]
        apply Finset.sum_congr rfl
        intro j hj
        rw [cc_apply,ih _ (lt_of_le_of_lt (erase_subset ..) (erase_ssubset hi))]
      exact mul_left_cancel₀ (by intro hz; have hsq:=parity_sq i s; rw [hz,zero_mul] at hsq;exact zero_ne_one hsq) hh
    · rw [not_nonempty_iff_eq_empty.mp he,pf,pf,paired_vac,paired_vac,star_one]
end
end Paper
#print axioms Paper.actualPortPfCc432
