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




/-! Direct actual row/column sums of each true registered block.
All scalar coefficients are the original contour banks; weak short
path hypotheses use the same copied or held field at each actual site. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def actualOldNativeExpProfile432(η K:ℝ)(z:LiftVector):ℝ:=
  K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))

def actualOldWeakSameCap432(η K δ:ℝ)(r:ℕ):ℝ:=
  2*K*(δ*(2/η)+Real.exp (-(η/2)*(r:ℝ)))*actualOldNativeLiftGeom432 (η/2)

def actualOldWeakMixedCap432(η K δ:ℝ)(L r:ℕ):ℝ:=
  2*(K/(L:ℝ)^2)*(δ*(2*(L:ℝ)/η+2*L)+Real.exp (-(η/2)*((r:ℝ)-2*L)/L))*
    actualOldNativeLiftGeom432 (η/2)

theorem actualOldNativeContourLengthEq432(z:LiftVector):
    (canonicalRoute z).length=actualOrdinaryEllCoverLength432 z:=by
  rw [canonicalRoute_length];rfl

def actualOldPhysicalSameRowWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(x:Site n):Prop:=
  ∀z:LiftVector,(canonicalRoute z).length≤r→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

def actualOldPhysicalSameColWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(y:Site n):Prop:=
  ∀x:Site n,∀z:LiftVector,(canonicalRoute z).length≤r→endSigned x (canonicalRoute z)=y→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

section Same
variable {n:ℕ}[NeZero n]{A B:Type}[Fintype A][Fintype B]
variable (F:FlatSymbol A B)(η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
variable (U:Config n)(R:ℕ)
include hη hK hc

theorem actualOldNativeSameCutColumnCap432(y:Site n)(b:B)(cb:Fin 3):
    ∑x:Site n×A×Fin 3,|actualCanonicalGaugeCoefficient F U R x.1 y x.2.1 b x.2.2 cb|≤
    (3*(Fintype.card A:ℝ)*K)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑x:Site n×A×Fin 3,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeSameCutAbsEntry432 F U R x.1 y x.2.1 b x.2.2 cb H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z x.2.1 b))
    _≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelColumnIndicatorMass432 y H hH h0
    _=_:=by rw [show H=fun z=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η K hη];simp [Fintype.card_prod];ring

theorem actualOldNativeSameFlatRowCap432(x:Site n)(a:A)(ca:Fin 3):
    ∑y:Site n×B×Fin 3,|actualOldUncutFlatCanonical432 F x y.1 a y.2.1 ca y.2.2|≤
    (3*(Fintype.card B:ℝ)*K)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeSameFlatAbsEntry432 F x y.1 a y.2.1 ca y.2.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z a y.2.1))
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by rw [show H=fun z=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η K hη];simp [Fintype.card_prod];ring

theorem actualOldNativeSameWeakRowCap432(r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
    (x:Site n)(a:A)(ca:Fin 3)(hWeak:actualOldPhysicalSameRowWeak432 U r δ x):
    ∑y:Site n×B×Fin 3,|actualCanonicalGaugeCoefficient F U R x y.1 a y.2.1 ca y.2.2-
      actualOldUncutFlatCanonical432 F x y.1 a y.2.1 ca y.2.2|≤
    3*(Fintype.card B:ℝ)*actualOldWeakSameCap432 η K δ r:=by
  let H:=actualOldNativeWeakProfile432 η K 1 0 δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η K 1 0 δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeActualWeakSameEntry432 F U R r hr δ η K hδ hη hK
        x y.1 a y.2.1 ca y.2.2
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc z a y.2.1)
        (fun z _ hz=>hWeak z hz))
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by
      rw [show H=actualOldNativeWeakProfile432 η K 1 0 δ r from rfl,actualOldNativeWeakProfileMass432 η K 1 0 δ r hη]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,actualOldWeakSameCap432,one_mul,mul_zero,add_zero,div_one,mul_one,sub_zero]
      ring

theorem actualOldNativeSameWeakColCap432(r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
    (y:Site n)(b:B)(cb:Fin 3)(hWeak:actualOldPhysicalSameColWeak432 U r δ y):
    ∑x:Site n×A×Fin 3,|actualCanonicalGaugeCoefficient F U R x.1 y x.2.1 b x.2.2 cb-
      actualOldUncutFlatCanonical432 F x.1 y x.2.1 b x.2.2 cb|≤
    3*(Fintype.card A:ℝ)*actualOldWeakSameCap432 η K δ r:=by
  let H:=actualOldNativeWeakProfile432 η K 1 0 δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η K 1 0 δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑x:Site n×A×Fin 3,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeActualWeakSameEntry432 F U R r hr δ η K hδ hη hK
        x.1 y x.2.1 b x.2.2 cb
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc z x.2.1 b)
        (fun z hh hz=>hWeak x.1 z hz hh))
    _≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelColumnIndicatorMass432 y H hH h0
    _=_:=by 
      rw [show H=actualOldNativeWeakProfile432 η K 1 0 δ r from rfl,actualOldNativeWeakProfileMass432 η K 1 0 δ r hη]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,actualOldWeakSameCap432,one_mul,mul_zero,add_zero,div_one,mul_one,sub_zero]
      ring

end Same
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWeakRowCap432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWeakColCap432


/-! Mixed actual registered copied-field rows. Every finite source is
the true physical raw centered parent/residue, with full signed lifts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R r:ℕ)(δ:ℝ)
local notation "rr(" x ")" =>registeredResidue step.L step.hL x
local notation "mp(" x "," z ")" =>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (rr(x))) z)
local notation "Fibre"=>HistDoubledTwo×Fin 3

def actualOldPhysicalMixedRowWeak432(x:Site N.val):Prop:=
  ∀z:LiftVector,(mp(x,z)).length≤r→
    ∀e∈actualRouteReads x (mp(x,z)),chord (Ubar e)≤δ

def actualOldPhysicalMixedColWeak432(y:Site M.val):Prop:=
  ∀x:Site N.val,∀z:LiftVector,registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y→
    (mp(x,z)).length≤r→∀e∈actualRouteReads x (mp(x,z)),chord (Ubar e)≤δ

variable (η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hc:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
variable (hNM:N.val=step.L*M.val)
include hη hK hc

include hNM in
theorem actualOldNativeMixedCutColumnCap432(y:Site M.val)(b:Fibre):
    ∑x:Site N.val×Fibre,|registeredOrdinaryMf S step row Ubar R x.1 y x.2.1 b.1 x.2.2 b.2|≤
    36*K*(step.L:ℝ)^2*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η (K/(step.L:ℝ)^2)
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η _ hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑x:Site N.val×Fibre,∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x.1) z y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeMixedCutAbsEntry432 S step row Ubar R x.1 y x.2.1 b.1 x.2.2 b.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc (rr(x.1)) z x.2.1 b.1))
    _≤(36*(step.L:ℝ)^4)*∑'z:LiftVector,H z:=
      actualOldNativeMixedColumnIndicatorMass432 step hNM y H hH h0
    _=_:=by rw [show H=fun z=>K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η (K/(step.L:ℝ)^2) hη]
            have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
            field_simp [hL] <;> ring

theorem actualOldNativeMixedFlatRowCap432(x:Site N.val)(a:Fibre):
    ∑y:Site M.val×Fibre,|actualOldUncutFlatMf432 S step row x y.1 a.1 y.2.1 a.2 y.2.2|≤
    36*(K/(step.L:ℝ)^2)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η (K/(step.L:ℝ)^2)
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η _ hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:Site M.val×Fibre,∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeMixedFlatAbsEntry432 S step row x y.1 a.1 y.2.1 a.2 y.2.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc (rr(x)) z a.1 y.2.1))
    _≤36*∑'z:LiftVector,H z:=actualOldNativeMixedRowIndicatorMass432 step x H hH h0
    _=_:=by rw [show H=fun z=>K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η (K/(step.L:ℝ)^2) hη];ring

theorem actualOldNativeMixedWeakRowCap432(hr:r≤R)(hδ:0≤δ)(x:Site N.val)(a:Fibre)
    (hWeak:actualOldPhysicalMixedRowWeak432 step Ubar r δ x):
    ∑y:Site M.val×Fibre,|registeredOrdinaryMf S step row Ubar R x y.1 a.1 y.2.1 a.2 y.2.2-
      actualOldUncutFlatMf432 S step row x y.1 a.1 y.2.1 a.2 y.2.2|≤
    36*actualOldWeakMixedCap432 η K δ step.L r:=by
  let H:=actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η _ _ _ δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑y:Site M.val×Fibre,∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeActualWeakMixedEntry432 S step row Ubar R r hr δ η K hδ hη hK
        x y.1 a.1 y.2.1 a.2 y.2.2
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc (rr(x)) z a.1 y.2.1)
        (fun z _ hz=>hWeak z hz))
    _≤36*∑'z:LiftVector,H z:=actualOldNativeMixedRowIndicatorMass432 step x H hH h0
    _=_:=by rw [show H=actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r from rfl,actualOldNativeWeakProfileMass432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r hη]
            rfl

include hNM in
theorem actualOldNativeMixedWeakColCap432(hr:r≤R)(hδ:0≤δ)(y:Site M.val)(b:Fibre)
    (hWeak:actualOldPhysicalMixedColWeak432 step Ubar r δ y):
    ∑x:Site N.val×Fibre,|registeredOrdinaryMf S step row Ubar R x.1 y x.2.1 b.1 x.2.2 b.2-
      actualOldUncutFlatMf432 S step row x.1 y x.2.1 b.1 x.2.2 b.2|≤
    36*(step.L:ℝ)^4*actualOldWeakMixedCap432 η K δ step.L r:=by
  let H:=actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η _ _ _ δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑x:Site N.val×Fibre,∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x.1) z y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeActualWeakMixedEntry432 S step row Ubar R r hr δ η K hδ hη hK
        x.1 y x.2.1 b.1 x.2.2 b.2
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc (rr(x.1)) z x.2.1 b.1)
        (fun z hh hz=>hWeak x.1 z hh hz))
    _≤(36*(step.L:ℝ)^4)*∑'z:LiftVector,H z:=actualOldNativeMixedColumnIndicatorMass432 step hNM y H hH h0
    _=_:=by rw [show H=actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r from rfl,actualOldNativeWeakProfileMass432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r hη]
            rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedWeakRowCap432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedWeakColCap432
