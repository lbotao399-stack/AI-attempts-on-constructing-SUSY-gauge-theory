import ActualOldRegisteredPhysicalAbsoluteRowReceipts432
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite original bounded lift geometric moment, uniform in
cut and physical period. The 1d digit maps inject into sign and
absolute displacement; no new path label or asymptotic argument.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualOldDigitSignAbs432(R:ℕ)(d:Fin (2*R+1)):Bool×Fin (R+1):=
  (decide (d.val≤R),⟨((d.val:ℤ)-(R:ℤ)).natAbs,by
    have hd:=d.isLt
    omega⟩)

theorem actualOldDigitSignAbsInject432(R:ℕ):Function.Injective (actualOldDigitSignAbs432 R):=by
  intro a b h
  apply Fin.ext
  have hs:=congrArg Prod.fst h
  have hm:=congrArg (fun q:Bool×Fin (R+1)=>q.2.val) h
  change decide (a.val≤R)=decide (b.val≤R) at hs
  change ((a.val:ℤ)-(R:ℤ)).natAbs=((b.val:ℤ)-(R:ℤ)).natAbs at hm
  by_cases ha:a.val≤R <;> by_cases hb:b.val≤R <;> simp [ha,hb] at hs <;> omega

theorem actualOldOneDigitGeom432(R:ℕ)(q:ℝ)(hq:0≤q)(hq1:q<1):
    ∑d:Fin (2*R+1),q^((d.val:ℤ)-(R:ℤ)).natAbs≤2/(1-q):=by
  classical
  let I:=actualOldDigitSignAbs432 R
  have hsum:(∑d:Fin (2*R+1),q^((d.val:ℤ)-(R:ℤ)).natAbs)=
      ∑u∈Finset.univ.image I,q^u.2.val:=by
    rw [Finset.sum_image (fun a _ b _ h=>actualOldDigitSignAbsInject432 R h)]
    rfl
  rw [hsum]
  calc
    _≤∑u:Bool×Fin (R+1),q^u.2.val:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>pow_nonneg hq _)
    _=2*(∑j:Fin (R+1),q^j.val):=by rw [Fintype.sum_prod_type];simp [Finset.sum_const,nsmul_eq_mul]
    _≤2/(1-q):=by
      have hs:Summable (fun j:ℕ=>q^j):=summable_geometric_of_lt_one hq hq1
      have ht:∑j:Fin (R+1),q^j.val≤(1-q)⁻¹:=by
        rw [Fin.sum_univ_eq_sum_range,←tsum_geometric_of_lt_one hq hq1]
        exact Finset.sum_le_tsum _ (fun j _=>pow_nonneg hq j) hs
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem actualOldFourDimLiftGeom432(R:ℕ)(η:ℝ)(hη:0<η):
    ∑u:Fin 4→Fin (2*R+1),
      Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))≤
      (2/(1-Real.exp (-η)))^4:=by
  classical
  let q:=Real.exp (-η)
  have hq:0≤q:=Real.exp_nonneg _
  have hq1:q<1:=by dsimp [q];rw [←Real.exp_zero];apply Real.exp_lt_exp.mpr;linarith
  have he:∀u:Fin 4→Fin (2*R+1),
      Real.exp (-η*((canonicalRoute (boundedLiftVector R u)).length:ℝ))=
       ∏i:Fin 4,q^((u i).val-(R:ℤ)).natAbs:=by
    intro u
    rw [canonicalRoute_length,Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold q boundedLiftVector
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  have hp:(∑u:Fin 4→Fin (2*R+1),∏i:Fin 4,q^((u i).val-(R:ℤ)).natAbs)=
    (∑d:Fin (2*R+1),q^((d.val:ℤ)-(R:ℤ)).natAbs)^4:=by
    simpa [Finset.prod_const] using (Finset.sum_prod_piFinset
      (ι:=Fin 4) (s:=(Finset.univ:Finset (Fin (2*R+1))))
      (fun _ d=>q^((d.val:ℤ)-(R:ℤ)).natAbs))
  rw [hp]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>pow_nonneg hq _))
    (actualOldOneDigitGeom432 R q hq hq1) 4

end
end Step17Source.Occupied.Marked
