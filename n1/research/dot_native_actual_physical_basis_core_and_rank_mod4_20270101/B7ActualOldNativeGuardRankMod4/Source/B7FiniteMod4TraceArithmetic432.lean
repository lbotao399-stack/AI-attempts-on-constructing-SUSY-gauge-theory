import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.ModEq

/-! Pure finite arithmetic: unchanged upper rank, zero reference index,
and mod-four projector rank congruence imply the index trace is 4k.
No rank expression normalization in this arithmetic lemma. -/
namespace Paper

theorem actualPortMod4TraceArithmetic432 (p r r₀:ℕ)(T T₀:ℂ)
    (ht:T=(p:ℂ)-r)(ht₀:T₀=(p:ℂ)-r₀)(hz:T₀=0)(hm:r≡r₀ [MOD 4]):
    ∃k:ℤ,T=4*k:=by
  have hp:(p:ℂ)=(r₀:ℂ):=sub_eq_zero.mp (ht₀.symm.trans hz)
  obtain ⟨k,hk⟩:=Nat.modEq_iff_dvd.mp hm
  refine ⟨k,?_⟩
  rw [ht,hp]
  exact_mod_cast hk
theorem actualPortMod4TraceTwoUpperArithmetic432 (p p₀ r r₀:ℕ)(T T₀:ℂ)
    (hp:p=p₀)(ht:T=(p:ℂ)-r)(ht₀:T₀=(p₀:ℂ)-r₀)(hz:T₀=0)(hm:r≡r₀ [MOD 4]):
    ∃k:ℤ,T=4*k:=by
  subst p₀
  exact actualPortMod4TraceArithmetic432 p r r₀ T T₀ ht ht₀ hz hm
end Paper
#print axioms Paper.actualPortMod4TraceArithmetic432

#print axioms Paper.actualPortMod4TraceTwoUpperArithmetic432
