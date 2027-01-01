import ActualOldRegisteredSameLevelAbsoluteSums432
import ActualOldRegisteredCutSupport432

/-! Exact original exponentially weighted retained selector ell
row price. The native periodic physical distance is no larger
than each genuine lifted path length, including wrap; the
coefficient moment is spent before sum and no selector bit or
numerical nonzero pruning is used. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeOwnerFineCount851
noncomputable section
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "F" => RegisteredFace N.val

theorem actualOldCanonicalLiftDist432(cut:Paper.Lattice N)(x:Site N.val)(z:LiftVector):
    nativeSupDist (toNativeSite (endSigned x (canonicalRoute z))) (toNativeSite x)≤
      (canonicalRoute z).length:=by
  rw [nativeSupSymm]
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨z,actualOldCanonicalSiteNativeLift432 cut x z,?_⟩
  intro i
  rw [canonicalRoute_length,←Int.natCast_natAbs]
  exact_mod_cast Finset.single_le_sum (fun j _=>Nat.zero_le ((z j).natAbs)) (Finset.mem_univ i)

theorem actualOldWeightedEllEntryAbs432(F0:FlatSymbol HistTwo HistTwo)(U:Config N.val)
    (cut:Paper.Lattice N)(R:ℕ)(rsel:ℝ)(hrsel:0<rsel)(p q:F)(a b:Fin 3):
    |actualCanonicalGaugeCoefficient F0 U R p.1 q.1 p.2 q.2 a b|*
      Real.exp (registeredFaceDistance p q/rsel)≤
    ∑u:Fin 4→Fin (2*R+1),
      let z:=boundedLiftVector R u
      if endSigned p.1 (canonicalRoute z)=q.1 then
        |actualPhysicalFourierCoefficient F0 z p.2 q.2|*
          Real.exp (((canonicalRoute z).length:ℝ)/rsel) else 0:=by
  classical
  have h:=mul_le_mul_of_nonneg_right (actualOldSameLevelEntryAbs432 F0 U R p.1 q.1 p.2 q.2 a b)
    (Real.exp_nonneg _)
  refine h.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  dsimp
  split
  · rename_i he
    have hd:=actualOldCanonicalLiftDist432 cut p.1 (boundedLiftVector R u)
    rw [he] at hd
    have hr:registeredFaceDistance p q≤((canonicalRoute (boundedLiftVector R u)).length:ℝ):=by
      unfold registeredFaceDistance
      exact_mod_cast hd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hr hrsel.le)) (abs_nonneg _)
  · simp

theorem actualOldWeightedEllRowAbs432(F0:FlatSymbol HistTwo HistTwo)(U:Config N.val)
    (cut:Paper.Lattice N)(R:ℕ)(rsel:ℝ)(hrsel:0<rsel)(p:F)(a:Fin 3):
    ∑ q:F,∑b:Fin 3,|actualCanonicalGaugeCoefficient F0 U R p.1 q.1 p.2 q.2 a b|*
      Real.exp (registeredFaceDistance p q/rsel)≤
    3*(∑u:Fin 4→Fin (2*R+1),∑I:HistTwo,
      |actualPhysicalFourierCoefficient F0 (boundedLiftVector R u) p.2 I|*
        Real.exp (((canonicalRoute (boundedLiftVector R u)).length:ℝ)/rsel)):=by
  classical
  calc
    _≤∑q:F,∑b:Fin 3,∑u:Fin 4→Fin (2*R+1),
      if endSigned p.1 (canonicalRoute (boundedLiftVector R u))=q.1 then
        |actualPhysicalFourierCoefficient F0 (boundedLiftVector R u) p.2 q.2|*
          Real.exp (((canonicalRoute (boundedLiftVector R u)).length:ℝ)/rsel) else 0:=
      Finset.sum_le_sum (fun q _=>Finset.sum_le_sum (fun b _=>actualOldWeightedEllEntryAbs432 F0 U cut R rsel hrsel p q a b))
    _=_:=by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site N.val)))]
      simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
end
end Step17Source.Occupied.Marked
