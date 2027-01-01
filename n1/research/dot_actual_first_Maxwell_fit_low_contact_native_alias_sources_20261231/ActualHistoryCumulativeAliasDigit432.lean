import ActualHistoryCumulativeDigitFilter432
import ActualHistoryIntegerMomentumPeriod432

/-! Each actual nested centered ordinary alias occurs exactly
once after cumulative digit refinement. No artificial hard2
centered-box alias law, and no lost line phase. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistAliasDigitEquiv432 (A B:ℕ):
    HistAlias A×HistAlias B≃HistAlias (A*B) where
  toFun x i:=finProdFinEquiv (x.1 i,x.2 i)
  invFun x:=(fun i=>(finProdFinEquiv.symm (x i)).1,
    fun i=>(finProdFinEquiv.symm (x i)).2)
  left_inv x:=by
    apply Prod.ext <;> funext i <;> simp
  right_inv x:=by
    funext i
    exact finProdFinEquiv.apply_symm_apply (x i)

/-- Outer coarse alias B, inner fine alias A; centered digit
is l_B+B*l_A with exact odd center correction. -/
theorem actualHistAliasNestedMomentum432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1)
    (p:HistMomentum)(a:HistAlias A)(b:HistAlias B):
    histAliasMomentum A (histAliasMomentum B p b) a=
      histAliasMomentum (A*B) p (actualHistAliasDigitEquiv432 A B (a,b)):=by
  have hAc:(A:ℂ)≠0:=by exact_mod_cast (show A≠0 by omega)
  have hBc:(B:ℂ)≠0:=by exact_mod_cast (show B≠0 by omega)
  have hc:=actualHistOddCenterMul432 B A hB hA
  funext i
  simp only [histAliasMomentum,actualHistAliasDigitEquiv432,Equiv.coe_fn_mk,
    finProdFinEquiv_apply_val,hc,Nat.cast_mul,Nat.cast_add]
  field_simp [hAc,hBc] <;> ring

theorem actualHistAliasDigitPrincipal432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1)
    (a:HistAlias A)(b:HistAlias B):
    actualHistAliasDigitEquiv432 A B (a,b)=histPrincipalAlias (A*B)
      (Nat.mul_pos (by omega) (by omega))↔
      a=histPrincipalAlias A (by omega) ∧ b=histPrincipalAlias B (by omega):=by
  have he:actualHistAliasDigitEquiv432 A B
      (histPrincipalAlias A (by omega),histPrincipalAlias B (by omega))=
      histPrincipalAlias (A*B) (Nat.mul_pos (by omega) (by omega)):=by
    funext i
    apply Fin.ext
    simp [actualHistAliasDigitEquiv432,histPrincipalAlias,finProdFinEquiv_apply_val,
      actualHistOddCenterMul432 B A hB hA]
  rw [←he]
  exact ⟨fun h=>Prod.mk.inj (Equiv.injective _ h),fun h=>by rw [h.1,h.2]⟩

/-- The actual lifted outer momentum differs from A times the
inner by an integer period, retained in the physical filter. -/
def actualHistAliasOffset432 (A:ℕ)(a:HistAlias A):ActualHistoryIntShift432:=
  fun i=>(a i).val-(((A-1)/2:ℕ):ℤ)

theorem actualHistNestedLift432 (A:ℕ)(hA:0<A)(q:HistMomentum)(a:HistAlias A):
    actualHistScaleUp432 A (histAliasMomentum A q a)=
      actualHistoryMomentumTranslate432 q (actualHistAliasOffset432 A a):=by
  have hAc:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
  funext i
  have hoff : ((actualHistAliasOffset432 A a i : ℤ) : ℂ) =
      ((a i).val : ℂ) - (((A-1)/2 : ℕ) : ℂ) := by
    unfold actualHistAliasOffset432
    simp only [Int.cast_sub, Int.cast_natCast]
  simp only [actualHistScaleUp432,histAliasMomentum,actualHistoryMomentumTranslate432,hoff]
  field_simp [hAc] <;> ring

theorem actualHistNestedOuterFilter432 (A B J:ℕ)(hA:0<A)
    (q:HistMomentum)(a:HistAlias A)(i:Fin 4):
    histFilter B J (actualHistScaleUp432 A (histAliasMomentum A q a)) i=
      histFilter B J q i:=by
  rw [actualHistNestedLift432 A hA q a]
  exact actualHistFilterPeriod432 B J q (actualHistAliasOffset432 A a) i

theorem actualHistNestedOuterFilterStar432 (A B J:ℕ)(hA:0<A)
    (q:HistMomentum)(a:HistAlias A)(i:Fin 4):
    histFilterStar B J (actualHistScaleUp432 A (histAliasMomentum A q a)) i=
      histFilterStar B J q i:=by
  rw [actualHistNestedLift432 A hA q a]
  exact actualHistFilterStarPeriod432 B J q (actualHistAliasOffset432 A a) i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAliasNestedMomentum432
#print axioms Step17Source.Occupied.HardTwo.actualHistAliasDigitPrincipal432
