import ActualExplicitGaugeChartJan02

/-! Exact gauge-only selected row carrier with original total copied
predictor completion exposed. It is independent of completion at
nonread/unselected noise bonds. The actual original total completion
and selected weak nonzero receipt still need registration; this does
not invent a fallback or replace the moving raw predictor law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read Key I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
   C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)

/-- Literal original copied input except the original total physical
Qcopy is exposed; all other fields are exact original old physical
registered rows with same copied construction. -/
def actualExplicitCopiedInputQJan02(Qcopy:Config M.val)(h:H):
    Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val):=
  let Ubar:=actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF V h
  registeredOrdinaryInput (actualOldDiagonalHistory432 C.gaugeHs)
    C.gaugeStep C.row v Ubar Ubar
    (actualOldOrdinarySignedNativeField432 M C.cutC V h)
    (actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h) cut

def actualExplicitRawLQJan02(Qcopy:Config M.val)
    (a:ActualOldAllChannelInputRow432 N M)(q:ActualOldFineCol432 N.val):ℝ:=
  let X:=actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1
  Real.sqrt (1/384:ℝ) * match a.2 with
  | .inl (f,i,c)=>if i=0 then Real.sqrt C.row.cdfine*
        actualOldAllChannelPhysicalDF432 (V:=V) (step:=C.gaugeStep) (cutF:=C.cutF) a.1 f c q
      else ∑ u:RegisteredFace N.val×Fin 3,X.ell (f,c) u*
        actualOldAllChannelPhysicalDF432 (V:=V) (step:=C.gaugeStep) (cutF:=C.cutF) a.1 u.1 u.2 q
  | .inr (b,c)=>-Real.sqrt C.gaugeStep.κ*T.physicalDQ a.1 b c q

def actualExplicitRawOffsetQJan02(Qcopy:Config M.val)
    (a:ActualOldAllChannelInputRow432 N M):ℝ:=
  let D:=(actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval
  Real.sqrt (1/384:ℝ) * match a.2 with
  | .inl f=>D.fine f-pull D (.inl f)
  | .inr b=>D.noise b-pull D (.inr b)

theorem actualExplicitRawLQ_independentJan02(Q1 Q2:Config M.val)
    (a:ActualOldAllChannelInputRow432 N M)(q:ActualOldFineCol432 N.val):
    actualExplicitRawLQJan02 P V T v cut Q1 a q=
      actualExplicitRawLQJan02 P V T v cut Q2 a q:=by
  rcases a with ⟨h,a⟩
  cases a <;> rfl

theorem actualExplicitFineOffsetQ_independentJan02(Q1 Q2:Config M.val)
    (h:H)(f:FC (RegisteredFace N.val)):
    actualExplicitRawOffsetQJan02 P V v cut Q1 (h,.inl f)=
      actualExplicitRawOffsetQJan02 P V v cut Q2 (h,.inl f):=by
  rfl

theorem actualExplicitNoiseOffsetQ_localJan02(Q1 Q2:Config M.val)
    (h:H)(b:BC (RegisteredBond M.val))
    (hlocal:actualOldOrdinarySignedNativeField432 M C.cutC Q1 h b.1=
      actualOldOrdinarySignedNativeField432 M C.cutC Q2 h b.1):
    actualExplicitRawOffsetQJan02 P V v cut Q1 (h,.inr b)=
      actualExplicitRawOffsetQJan02 P V v cut Q2 (h,.inr b):=by
  change Real.sqrt (1/384:ℝ)*
      (Real.sqrt C.gaugeStep.κ*curvature
        (actualOldOrdinarySignedNativeField432 M C.cutC V h b.1 *
        (actualOldOrdinarySignedNativeField432 M C.cutC Q1 h b.1)⁻¹) b.2-
        pull (actualExplicitCopiedInputQJan02 P V v cut Q1 h).eval (.inr b))=
    Real.sqrt (1/384:ℝ)*
      (Real.sqrt C.gaugeStep.κ*curvature
        (actualOldOrdinarySignedNativeField432 M C.cutC V h b.1 *
        (actualOldOrdinarySignedNativeField432 M C.cutC Q2 h b.1)⁻¹) b.2-
        pull (actualExplicitCopiedInputQJan02 P V v cut Q2 h).eval (.inr b))
  have hp:pull (actualExplicitCopiedInputQJan02 P V v cut Q1 h).eval (.inr b)=
    pull (actualExplicitCopiedInputQJan02 P V v cut Q2 h).eval (.inr b):=rfl
  rw [hlocal,hp]

variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep)
  (cutF:=C.cutF) sites r Tree cut
local notation "sb"=>actualOldOrdinarySelectNoise432 T sites r Tree
local notation "frozenVec"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites r Tree
  (actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V)
    UF dchart cfrozen v.t χfrozen)

def actualExplicitSelectedRowsQJan02(Qcopy:Config M.val):
    XuGap.Sprint19.Rows (ActualOldFineCol432 N.val)(ActualOldAllChannelInputRow432 N M) where
  L a q:=if (match a.2 with | .inl (f,_,_)=>sf a.1 f | .inr (b,_)=>sb a.1 b) then
    actualExplicitRawLQJan02 P V T v cut Qcopy a q else 0
  f a:=if (match a.2 with | .inl (f,_,_)=>sf a.1 f | .inr (b,_)=>sb a.1 b) then
    actualExplicitRawOffsetQJan02 P V v cut Qcopy a+
     ∑q,actualExplicitRawLQJan02 P V T v cut Qcopy a q*frozenVec q else 0

theorem actualExplicitSelectedLQ_independentJan02(Q1 Q2:Config M.val)
    (a:ActualOldAllChannelInputRow432 N M)(q:ActualOldFineCol432 N.val):
    (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Q1).L a q=
      (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Q2).L a q:=by
  unfold actualExplicitSelectedRowsQJan02
  split
  · exact actualExplicitRawLQ_independentJan02 P V T v cut Q1 Q2 a q
  · rfl

theorem actualExplicitSelectedOffsetQ_localJan02(Q1 Q2:Config M.val)
    (hlocal:∀h:H,∀b:RegisteredBond M.val,sb h b=true→
      actualOldOrdinarySignedNativeField432 M C.cutC Q1 h b=
        actualOldOrdinarySignedNativeField432 M C.cutC Q2 h b)
    (a:ActualOldAllChannelInputRow432 N M):
    (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Q1).f a=
      (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Q2).f a:=by
  unfold actualExplicitSelectedRowsQJan02
  rcases a with ⟨h,a⟩
  rcases a with f|b
  · rcases f with ⟨p,i,c⟩
    by_cases hs:sf h p=true
    · simp only [hs,if_true]
      rw [actualExplicitFineOffsetQ_independentJan02 P V v cut Q1 Q2]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [actualExplicitRawLQ_independentJan02 P V T v cut Q1 Q2]
    · simp [hs]
  · rcases b with ⟨p,c⟩
    by_cases hs:sb h p=true
    · simp only [hs,if_true]
      rw [actualExplicitNoiseOffsetQ_localJan02 P V v cut Q1 Q2 h (p,c) (hlocal h p hs)]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [actualExplicitRawLQ_independentJan02 P V T v cut Q1 Q2]
    · simp [hs]


/-- Globally nonzero special case exactly matches the original old
definition on P's own gauge fields, not an old historical fit. -/
theorem actualExplicitSelectedRowsQ_globalJan02
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0):
    actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen
      (T.physicalPredictor hnz)=
      actualOldOrdinarySelectedRowsOnPhysicalChart432 T C.gaugeHs C.row v C.cutC hnz
        cut sites r Tree UF dchart cfrozen χfrozen:=rfl

local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
def actualExplicitGaugeChartWithCopyQJan02(Qcopy:Config M.val):
    ActualOrdinaryHeldPhysicalCoordinates N Act (ActualOldAllChannelInputRow432 N M):=
  actualOldOrdinaryNativeHeldChart432 N M C.gaugeStep.L V sites r Tree
    (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy)
    (actualExplicitGaugeUsedJan02 P sites r Sraw Zreads) UF unused y hy C.cutF

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualExplicitRawLQ_independentJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitFineOffsetQ_independentJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitNoiseOffsetQ_localJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedRowsQ_globalJan02

#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedLQ_independentJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedOffsetQ_localJan02
