import XuGap.ActualNativeComplexPeriod
namespace XuGap.ActualNativePuncturedPeriodic
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAliasSum XuGap.ActualNativeComplexPeriod
open XuGap.ActualNativeComplexCone XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandRealDenom947

def rawTerm (k:ℕ) (q:Fin 4→ℂ) (i:Fin 4):ℂ:=
  complexBox k q^8*(((2*k+1:ℕ):ℂ)⁻¹*Complex.sin (q i)/denom q)

def fullGraph (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4):ℂ:=
  ∑ r∈centeredAliases k,rawTerm k (complexAliasArg (2*k+1) p r) i

theorem rawTerm_periodic (k:ℕ) (q:Fin 4→ℂ) (n:Fin 4→ℤ) (i:Fin 4):
    rawTerm k (fun j=>q j+(n j:ℂ)*(2*(Real.pi:ℂ))) i=rawTerm k q i:=by
  unfold rawTerm
  rw [complexBox_periodic,denom_periodic,Complex.sin_add_int_mul_two_pi]

theorem fullGraph_shift (k:ℕ) (p:Fin 4→ℂ) (i j:Fin 4):
    fullGraph k (Function.update p j (p j+2*(Real.pi:ℂ))) i=fullGraph k p i:=by
  unfold fullGraph
  have hh (r:Alias) (hr:r∈centeredAliases k):
      rawTerm k (complexAliasArg (2*k+1) (Function.update p j (p j+2*(Real.pi:ℂ))) r) i=
        rawTerm k (complexAliasArg (2*k+1) p (nextAlias k j r)) i:=by
    rw [alias_shift]
    exact rawTerm_periodic k _ _ i
  calc
    _=∑ r∈centeredAliases k,rawTerm k (complexAliasArg (2*k+1) p (nextAlias k j r)) i:=
      Finset.sum_congr rfl hh
    _=∑ r∈(centeredAliases k).image (nextAlias k j),rawTerm k (complexAliasArg (2*k+1) p r) i:=by
      symm
      exact Finset.sum_image (fun r hr s hs he=>nextAlias_inj k j r s hr hs he)
    _=_:=by rw [nextAlias_image]

/-- Exact integer shifts in every coordinate, not just a representative
continuity assertion. -/
theorem fullGraph_periodic (k:ℕ) (i j:Fin 4) (p:Fin 4→ℂ):
    Function.Periodic (fun z:ℂ=>fullGraph k (Function.update p j z) i) (2*(Real.pi:ℂ)):=by
  intro z
  have h:=fullGraph_shift k (Function.update p j z) i j
  simpa [Function.update_self,Function.update_idem] using h

theorem fullGraph_int_shift (k:ℕ) (i j:Fin 4) (p:Fin 4→ℂ) (n:ℤ):
    fullGraph k (Function.update p j (p j+(n:ℂ)*(2*(Real.pi:ℂ)))) i=fullGraph k p i:=by
  have h:Function.Periodic (fun z:ℂ=>fullGraph k (Function.update p j z) i) ((n:ℤ) • (2*(Real.pi:ℂ))) :=
    (fullGraph_periodic k i j p).zsmul n
  have hh:=h (p j)
  simpa [zsmul_eq_mul,Function.update_eq_self] using hh

#print axioms XuGap.ActualNativePuncturedPeriodic.rawTerm_periodic
#print axioms XuGap.ActualNativePuncturedPeriodic.fullGraph_shift
#print axioms XuGap.ActualNativePuncturedPeriodic.fullGraph_periodic
#print axioms XuGap.ActualNativePuncturedPeriodic.fullGraph_int_shift
end
end XuGap.ActualNativePuncturedPeriodic
