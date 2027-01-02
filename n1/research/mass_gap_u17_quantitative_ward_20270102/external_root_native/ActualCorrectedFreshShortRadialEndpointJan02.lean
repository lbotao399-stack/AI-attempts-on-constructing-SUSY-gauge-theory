import ActualCorrectedFreshShortRadialGermJan02

/-! Exact local radial endpoint identity for the current true one-Used
compiler. It retains the explicit physical selector, original frozen
vector support, and same reference copied Q on required signed bonds.
No generic numeric endpoint callback. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualSelectedGramWindowBinding851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualCorrectedRadialFineOneJan02
    (Uan:Config N.val)(V:Config M.val)(L:ℕ)
    (fineRead Fargs:Finset (Link N.val))(a:Link N.val×Fin 3→ℝ)
    (hRead:∀ e∈fineRead,Uan e=
      (if e∈Fargs then actualFrameExpGroup (fun c=>a(e,c)) else 1)*
        centeredReplica (n:=N.val) L V e):
    actualCorrectedRadialFineJan02 Uan V L fineRead Fargs a 1=Uan:=by
  funext e
  by_cases he:e∈fineRead
  · simp only [actualCorrectedRadialFineJan02,he,if_true,one_smul]
    exact (hRead e he).symm
  · simp [actualCorrectedRadialFineJan02,he]

variable {Read Key I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "RR"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep)
  (cutF:=C.cutF) sites r Tree cut
local notation "sb"=>actualOldOrdinarySelectNoise432 T sites r Tree
local notation "select"=>fun (h:H) (a:InputRow (RegisteredFace N.val) (RegisteredBond M.val))=>
  match a with | .inl (f,_,_)=>sf h f | .inr (b,_)=>sb h b
local notation "frozenVec"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites r Tree
  (actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V)
    UF dchart cfrozen v.t χfrozen)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
variable (Qcopy Qone:Config M.val)(localRows:Finset RR)
local notation "A"=>actualExplicitGaugeChartWithCopyQJan02 P V T v cut sites r UF dchart cfrozen χfrozen
  Sraw Zreads unused y hy Qcopy
local notation "Dcopy"=>fun h=>(actualExplicitCopiedInputQJan02 P V v cut Qcopy h).eval

/-- No frozen affine debit on precisely the actual local required
selected row; the premise is support disjointness, not a value
bound on a new independent random f. -/
theorem actualCorrectedRadialEndpointFrozenZeroJan02
    (a:RR)(hRead:∀ q:Col,
      actualExplicitRawLQJan02 P V T v cut Qcopy a q=0 ∨ frozenVec q=0):
    (∑q:Col,actualExplicitRawLQJan02 P V T v cut Qcopy a q*frozenVec q)=0:=by
  apply Finset.sum_eq_zero
  intro q _
  rcases hRead q with h|h <;> simp [h]

/-- The original pull and its unmasked local replacement depend
on the corrected physical coarse input and M only, not on noise
Qcopy. The actual affine offset itself needs the corresponding
physical selected signed Q bond. -/
theorem actualCorrectedRadialEndpointPullJan02(a:RR):
    pull (actualExplicitCopiedInputQJan02 P V v cut Qone a.1).eval a.2-
      actualOldAnalyticPull432 (actualExplicitCopiedInputQJan02 P V v cut Qone a.1).eval a.2 =
    pull (actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval a.2-
      actualOldAnalyticPull432 (actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval a.2:=by
  rcases a with ⟨h,a⟩
  cases a <;> rfl

/-- Radial unmasked offset at s=1 is precisely the fAN correction
to original raw offset. No extra β or outer profile here. -/
theorem actualCorrectedRadialEndpointOffsetJan02(a:RR):
    Real.sqrt (1/384:ℝ)*(match a.2 with
      | .inl f=>(actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval.fine f-
          actualOldAnalyticPull432 (actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval (.inl f)
      | .inr b=>(actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval.noise b-
          actualOldAnalyticPull432 (actualExplicitCopiedInputQJan02 P V v cut Qcopy a.1).eval (.inr b))=
    actualExplicitRawOffsetQJan02 P V v cut Qcopy a+
      Real.sqrt (1/384:ℝ)*(pull (Dcopy a.1) a.2-actualOldAnalyticPull432 (Dcopy a.1) a.2):=by
  rcases a with ⟨h,a⟩
  cases a <;> simp only [actualExplicitRawOffsetQJan02] <;> ring

/-- Actual complete original no-frozen and selected local copied
predictor receipts suffice for the literal endpoint row identity.
Off-local rows unchanged. Here the compiler's OG.selected is to
be unfolded to select, the original raw physical selector. -/
theorem actualCorrectedRadialEndpointRowsJan02
    (hQ:∀ h:H,∀ b:RegisteredBond M.val,
      (∃c:Fin 3,(h,.inr (b,c))∈localRows)→sb h b=true→
      actualOldOrdinarySignedNativeField432 M C.cutC Qone h b=
        actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h b)
    (hRead:∀a∈localRows,select a.1 a.2=true→∀q:Col,
      actualExplicitRawLQJan02 P V T v cut Qcopy a q=0 ∨ frozenVec q=0):
    actualCorrectedRadialShortRowsJan02 P A v cut select localRows V T Qone=
      actualCorrectedShortAffineRowsJan02 A Dcopy select localRows:=by
  classical
  have hAf:A.rows=actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy:=rfl
  congr 1
  · funext a q
    by_cases ha:a∈localRows
    · simp only [actualCorrectedRadialShortRowsJan02,ha,if_true,
        actualCorrectedShortAffineRowsJan02,hAf,actualExplicitSelectedRowsQJan02]
      split
      · exact actualExplicitRawLQ_independentJan02 P V T v cut Qone Qcopy a q
      · rfl
    · simp [actualCorrectedRadialShortRowsJan02,actualCorrectedShortAffineRowsJan02,ha]
  · funext a
    by_cases ha:a∈localRows
    · by_cases hs:select a.1 a.2=true
      · have hz:=actualCorrectedRadialEndpointFrozenZeroJan02
          (P:=P)(V:=V)(T:=T)(v:=v)(cut:=cut)(sites:=sites)(r:=r)
          (UF:=UF)(dchart:=dchart)(cfrozen:=cfrozen)(χfrozen:=χfrozen) Qcopy a (hRead a ha hs)
        have hOff:actualExplicitRawOffsetQJan02 P V v cut Qone a=
            actualExplicitRawOffsetQJan02 P V v cut Qcopy a:=by
          rcases a with ⟨h,a⟩
          rcases a with f|⟨b,c⟩
          · exact actualExplicitFineOffsetQ_independentJan02 P V v cut Qone Qcopy h f
          · exact actualExplicitNoiseOffsetQ_localJan02 P V v cut Qone Qcopy h (b,c)
              (hQ h b ⟨c,ha⟩ hs)
        simp only [actualCorrectedRadialShortRowsJan02,actualCorrectedShortAffineRowsJan02,
          ha,hs,if_true,and_true,hAf,actualExplicitSelectedRowsQJan02,hz,add_zero]
        rw [←actualCorrectedRadialEndpointPullJan02 P V v cut Qcopy Qone a]
        rw [←hOff]
        rcases a with ⟨h,a⟩
        cases a <;> simp only [actualExplicitRawOffsetQJan02] <;> ring
      · simp [actualCorrectedRadialShortRowsJan02,actualCorrectedShortAffineRowsJan02,
          actualExplicitSelectedRowsQJan02,hAf,ha,hs]
    · simp [actualCorrectedRadialShortRowsJan02,actualCorrectedShortAffineRowsJan02,ha]


/-- Actual endpoint current on the same A, from the literal
whole-row endpoint identity above. -/
theorem actualCorrectedRadialEndpointCurrentJan02
    (z:A.used→ℝ)(h:H)(p:InputRow (RegisteredFace N.val) (RegisteredBond M.val))
    (hR:actualCorrectedRadialShortRowsJan02 P A v cut select localRows V T Qone=
      actualCorrectedShortAffineRowsJan02 A Dcopy select localRows):
    actualCorrectedRadialShortCurrentJan02
      (actualCorrectedRadialShortRowsJan02 P A v cut select localRows V T Qone)
      (actualCorrectedShortAffineCoordinateJan02 A Dcopy select localRows z) 1 h p=
      actualCorrectedShortAffineCurrentJan02 A Dcopy select localRows z h p:=by
  rw [hR]
  simp [actualCorrectedRadialShortCurrentJan02,actualCorrectedShortAffineCurrentJan02]

theorem actualCorrectedRadialEndpointMeanJan02
    (h:H)(p:InputRow (RegisteredFace N.val) (RegisteredBond M.val))
    (hR:actualCorrectedRadialShortRowsJan02 P A v cut select localRows V T Qone=
      actualCorrectedShortAffineRowsJan02 A Dcopy select localRows):
    actualCorrectedRadialShortMeanJan02 A
      (actualCorrectedRadialShortRowsJan02 P A v cut select localRows V T Qone) h p=
      actualCorrectedShortAffineMeanJan02 A Dcopy select localRows h p:=by
  rw [hR]
  rfl

end
end Step17Source.Occupied.Marked
