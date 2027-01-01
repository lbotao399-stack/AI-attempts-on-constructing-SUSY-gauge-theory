import ActualOldNativePhysicalEndpointMass432

/-! True actual absolute entry caps for the curved cut and literal flat
uncut rows, on the same lifted coefficient envelope. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem actualOldNativeCutAbsoluteCover432{n:ℕ}[NeZero n](U:Config n)(x:Site n)(R:ℕ)
    (c H:LiftVector→ℝ)(p:LiftVector→List Step)(hit:LiftVector→Prop)
    (a b:Fin 3)(hH:Summable H)(h0:∀z,0≤H z)(hc:∀z,|c z|≤H z):
    |∑u:Fin 4→Fin (2*R+1),let z:=boundedLiftVector R u
      if hit z then if (p z).length≤R then c z*gaugeTransportEntry U x (p z) a b else 0 else 0|
    ≤∑'z:LiftVector,if hit z then H z else 0:=by
  classical
  let Q:LiftVector→ℝ:=fun z=>if hit z then H z else 0
  have hQ:Summable Q:=Summable.of_nonneg_of_le (fun z=>by dsimp [Q];split <;> simp_all)
    (fun z=>by dsimp [Q];split <;> simp_all) hH
  calc
    _≤∑u:Fin 4→Fin (2*R+1),|if hit (boundedLiftVector R u) then
      if (p (boundedLiftVector R u)).length≤R then
        c (boundedLiftVector R u)*gaugeTransportEntry U x (p (boundedLiftVector R u)) a b else 0 else 0|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑u:Fin 4→Fin (2*R+1),Q (boundedLiftVector R u):=by
      apply Finset.sum_le_sum
      intro u _
      let z:=boundedLiftVector R u
      dsimp [Q]
      by_cases h:hit z
      · rw [if_pos h,if_pos h]
        split
        · rw [abs_mul]
          exact ((mul_le_mul_of_nonneg_left (actualOldNativeGaugeEntryAbs432 U x (p z) a b)
            (abs_nonneg _)).trans_eq (mul_one _)).trans (hc z)
        · simpa using h0 z
      · change |if hit z then (if (p z).length≤R then c z*gaugeTransportEntry U x (p z) a b else 0) else 0|≤(if hit z then H z else 0)
        simp [h]
    _≤_:=actualOldNativeRegisteredFiniteCoverPositiveSum432 Q (fun z=>by dsimp [Q];split <;> simp_all) hQ R

theorem actualOldNativeUncutAbsoluteCover432(c H:LiftVector→ℝ)(hit:LiftVector→Prop)
    (a b:Fin 3)(hH:Summable H)(h0:∀z,0≤H z)(hc:∀z,|c z|≤H z):
    |∑'z:LiftVector,if hit z then c z*(if a=b then 1 else 0) else 0|
    ≤∑'z:LiftVector,if hit z then H z else 0:=by
  let f:LiftVector→ℝ:=fun z=>if hit z then c z*(if a=b then 1 else 0) else 0
  let Q:LiftVector→ℝ:=fun z=>if hit z then H z else 0
  have hQ:Summable Q:=Summable.of_nonneg_of_le (fun z=>by dsimp [Q];split <;> simp_all)
    (fun z=>by dsimp [Q];split <;> simp_all) hH
  have hF:∀z,‖f z‖≤Q z:=by
    intro z
    dsimp [f,Q]
    by_cases h:hit z
    · simp [h,Real.norm_eq_abs]
      by_cases he:a=b <;> simp [he,hc z,h0 z]
    · simp [h]
  have hS:Summable (fun z=>‖f z‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hF hQ
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hF hQ)

theorem actualOldNativeSameCutAbsEntry432{n:ℕ}[NeZero n]{A B:Type}
    (F:FlatSymbol A B)(U:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (H:LiftVector→ℝ)(hH:Summable H)(h0:∀z,0≤H z)
    (hc:∀z,|actualPhysicalFourierCoefficient F z a b|≤H z):
    |actualCanonicalGaugeCoefficient F U R x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then H z else 0:=by
  unfold actualCanonicalGaugeCoefficient
  rw [show (∑u:Fin 4→Fin (2*R+1),let z:=boundedLiftVector R u
      if (canonicalRoute z).length≤R∧endSigned x (canonicalRoute z)=y then
        actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x (canonicalRoute z) ca cb else 0)=
      ∑u:Fin 4→Fin (2*R+1),let z:=boundedLiftVector R u
      if endSigned x (canonicalRoute z)=y then if (canonicalRoute z).length≤R then
        actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x (canonicalRoute z) ca cb else 0 else 0 from by
          apply Finset.sum_congr rfl
          intro u _
          dsimp only
          by_cases h1:endSigned x (canonicalRoute (boundedLiftVector R u))=y <;>
            by_cases h2:(canonicalRoute (boundedLiftVector R u)).length≤R <;> simp [h1,h2]]
  convert actualOldNativeCutAbsoluteCover432 U x R (fun z=>actualPhysicalFourierCoefficient F z a b)
      H canonicalRoute (fun z=>endSigned x (canonicalRoute z)=y) ca cb hH h0 hc using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro u _
    dsimp only
    by_cases h:endSigned x (canonicalRoute (boundedLiftVector R u))=y <;> simp [h]
  · apply tsum_congr
    intro z
    by_cases h:endSigned x (canonicalRoute z)=y <;> simp [h]

theorem actualOldNativeSameFlatAbsEntry432{n:ℕ}[NeZero n]{A B:Type}
    (F:FlatSymbol A B)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (H:LiftVector→ℝ)(hH:Summable H)(h0:∀z,0≤H z)
    (hc:∀z,|actualPhysicalFourierCoefficient F z a b|≤H z):
    |actualOldUncutFlatCanonical432 F x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then H z else 0:=by
  unfold actualOldUncutFlatCanonical432
  convert actualOldNativeUncutAbsoluteCover432 (fun z=>actualPhysicalFourierCoefficient F z a b) H
    (fun z=>endSigned x (canonicalRoute z)=y) ca cb hH h0 hc using 1
  · congr 1
    apply tsum_congr
    intro z
    by_cases h:endSigned x (canonicalRoute z)=y <;> simp [h]
  · apply tsum_congr
    intro z
    by_cases h:endSigned x (canonicalRoute z)=y <;> simp [h]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R:ℕ)

theorem actualOldNativeMixedCutAbsEntry432(x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (H:LiftVector→ℝ)(hH:Summable H)(h0:∀z,0≤H z)
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤H z):
    |registeredOrdinaryMf S step row Ubar R x y a b ca cb|≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then H z else 0:=by
  unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
  exact actualOldNativeCutAbsoluteCover432 Ubar x R
    (fun z=>actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b)
    H (fun z=>canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z))
    (fun z=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y) ca cb hH h0 hc

theorem actualOldNativeMixedFlatAbsEntry432(x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (H:LiftVector→ℝ)(hH:Summable H)(h0:∀z,0≤H z)
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤H z):
    |actualOldUncutFlatMf432 S step row x y a b ca cb|≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then H z else 0:=
  actualOldNativeUncutAbsoluteCover432
    (fun z=>actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b)
    H (fun z=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y) ca cb hH h0 hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameCutAbsEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedCutAbsEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedFlatAbsEntry432
