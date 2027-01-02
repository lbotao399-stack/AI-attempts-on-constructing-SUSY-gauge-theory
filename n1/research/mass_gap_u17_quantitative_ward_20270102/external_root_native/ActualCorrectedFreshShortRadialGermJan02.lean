import ActualCorrectedShortAffineGermJan02
import ActualCorrectedCurrentProfileReadsJan02
import ActualExplicitGaugeChartWithCopyQJan02
import ActualOldCompactMeanMinNoCutLocusRebound432
import B7ActualOldShortGradedMayer432

/-! Actual local radial fields on the original short profile arguments.
No rescaling the standardized Gaussian z and no change to A's law.
The affine radial row retains the ORIGINAL selected geometry and
actual own-window roster; the coarse field and chosen copied reference
are evaluated along the local analytic germ. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Physical coarse axial radial: the actual fixed frame g is
retained, only its true local link logarithms are scaled. All
nonread links are untouched, no artificial additional source. -/
def actualCorrectedRadialCoarseJan02
    (V:Config M.val)(g:Site M.val→SU2)(Cargs:Finset (Link M.val))
    (s:ℝ) : Config M.val :=
  fun e=>if e∈Cargs then
    (g e.1)⁻¹*actualFrameExpGroup
      (s • actualOldCompactLogVector432
        (g e.1*V e*(g (advance e.1 e.2))⁻¹))*g (advance e.1 e.2)
  else V e

theorem actualCorrectedRadialCoarseOneJan02
    (V:Config M.val)(g:Site M.val→SU2)(Cargs:Finset (Link M.val))
    (hp:∀ e∈Cargs,chord (g e.1*V e*(g (advance e.1 e.2))⁻¹)<2):
    actualCorrectedRadialCoarseJan02 V g Cargs 1=V:=by
  funext e
  by_cases he:e∈Cargs
  · simp only [actualCorrectedRadialCoarseJan02,he,if_true,one_smul]
    rw [actualOldCompactLogExp432 _ (hp e he)]
    group
  · simp [actualCorrectedRadialCoarseJan02,he]

/-- Raw relative coordinates are the original actual a^an at the
chosen z; they are radially scaled themselves, NOT z (which would
incorrectly add a varying conditional mean). Every actual read
on the genuine no-frozen short hull is either this fine argument
or a tree copied link. Outside the complete read leave original
Uan, irrelevant by the actual complete-read theorem. -/
def actualCorrectedRadialFineJan02
    (Uan:Config N.val)(Vrad:Config M.val)(L:ℕ)
    (fineRead Fargs:Finset (Link N.val))
    (a:Link N.val×Fin 3→ℝ)(s:ℝ):Config N.val :=
  fun e=>if e∈fineRead then
    (if e∈Fargs then actualFrameExpGroup (s • (fun c=>a (e,c))) else 1)*
      centeredReplica (n:=N.val) L Vrad e
  else Uan e

variable {Read Key I J W:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J]
  [Fintype W][DecidableEq W]
local notation "H" => ActualFirstSignedChannel432
local notation "RR" => ActualOldAllChannelInputRow432 N M
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "Col" => Link N.val×Fin 3
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
variable (A:ActualOrdinaryHeldPhysicalCoordinates N W RR)
local notation "C" => P.common
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
variable (selected:H→InputRow F B→Bool)(localRows:Finset RR)

/-- At a radial V_s use its literal copied T_s and local normalized
Qcopy_s on the genuine protected hull. Recompute this *local*
unmasked proof source on the SAME original selected row roster
and own-window geometry; no fresh Gaussian or fitted state.
Off-roster the original A.rows are retained. -/
def actualCorrectedRadialShortRowsJan02
    (Vr:Config M.val)
    (Tr:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF Vr)
    (Qr:Config M.val):XuGap.Sprint19.Rows Col RR where
  L a q:=if a∈localRows then
    if selected a.1 a.2 then actualExplicitRawLQJan02 P Vr Tr v cut Qr a q else 0
    else A.rows.L a q
  f a:=if a∈localRows then
    if selected a.1 a.2 then
      let D:=(actualExplicitCopiedInputQJan02 P Vr v cut Qr a.1).eval
      Real.sqrt (1/384:ℝ) * (match a.2 with
        | .inl f=>D.fine f-actualOldAnalyticPull432 D (.inl f)
        | .inr b=>D.noise b-actualOldAnalyticPull432 D (.inr b))
    else 0
    else A.rows.f a

/-- Raw current uses the radially scaled actual physical relative
coordinates, not the varying own-window mean plus scaled z. -/
def actualCorrectedRadialShortCurrentJan02
    (R:XuGap.Sprint19.Rows Col RR)(ell:Col→ℝ)(s:ℝ)
    (h:H)(p:InputRow F B):ℝ:=
  (∑q:Col,R.L (h,p) q*(s*ell q))+R.f (h,p)

/-- Mean energy is a separate original label: its own-window mean
is recomputed from the SAME local radial physical reference rows,
with zero thermal amplitude. Do not use s times the endpoint mean. -/
def actualCorrectedRadialShortMeanJan02
    (R:XuGap.Sprint19.Rows Col RR)(h:H)(p:InputRow F B):ℝ:=
  (∑q:Col,R.L (h,p) q*
    actualHeldCoordinate A.w R 0 (fun _=>0) q)+R.f (h,p)

/-- One original graded exponent, same outer profile evaluated at
the endpoint; radial f is the genuine physical unprofiled source.
No separate grade Mayers. -/
def actualCorrectedRadialClassicalMayerJan02
    (f:ℝ→ℂ)(β:ℂ)(outer:ℝ)(ζ:ℂ):ℂ:=
  if outer=0 then 0 else
  actualOldGradedShortMayer432 (actualOldClassicalShortGrade432 f β outer) ζ

theorem actualCorrectedRadialClassicalMayerOneJan02
    (f:ℝ→ℂ)(β:ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)
    (h1:actualOldShortTaylor432 f 1=0):
    actualCorrectedRadialClassicalMayerJan02 f β outer 1=
      if outer=0 then 0 else Complex.exp (-β*(outer:ℂ)*f 1)-1:=by
  unfold actualCorrectedRadialClassicalMayerJan02
  split
  · rfl
  · exact actualOldClassicalShortMayerOne432 f β outer h0 h1

end
end Step17Source.Occupied.Marked
