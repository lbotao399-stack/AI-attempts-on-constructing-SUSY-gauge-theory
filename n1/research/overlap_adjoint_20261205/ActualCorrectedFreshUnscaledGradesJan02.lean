import ActualCorrectedFreshShortRadialEndpointJan02
import ActualCorrectedCurrentNonratioJan02
import ActualOldReversePhysicalAllWindowsCore432

/-! Direct actual physical local determinant and Haar radial grade
sources. Determinant uses the true all-physical own windows (incl
inactive identity), full-color diagonal root, NO new raw/z args.
Haar uses the actual endpoint aAN radius and one existing outer
profile. One original unscaled Mayer, no beta. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.NativeSchwartz
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I J W:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype W][DecidableEq W]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RR"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
variable (A:ActualOrdinaryHeldPhysicalCoordinates N W RR)
local notation "C"=>P.common
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(r:ℝ)(Qcopy:Config M.val)
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r

/-- Every actual possible row incident at a true active coordinate to one
of the three local determinant principal windows. Inactive identity
columns need no selected-row correction. No recursion into any
other own windows and no numerical nonzero selection. -/
def actualCorrectedDetTouchingRowsJan02(e:Link N.val):Finset RR:=by
  classical
  exact Finset.univ.filter fun a=>
    ∃c:Fin 3,∃q∈Win.patch (e,c),
        (∃i:W,A.w.loc i=q) ∧ q.1∈actualOldAffinePotentialPhysical432 T cut a

/-- The local determinant needs no new affine offset. The selected
L is recomputed only on the true complete touching rows, retaining
the original selector. Qcopy is immaterial to L. The full Gram
uses the same physical column-inactive identity completion. -/
def actualCorrectedDetRadialRowsJan02
    (selected:ActualFirstSignedChannel432→InputRow (RegisteredFace N.val) (RegisteredBond M.val)→Bool)
    (e:Link N.val)(Vr:Config M.val)
    (Tr:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF Vr):
    XuGap.Sprint19.Rows Col RR:=
  { A.rows with L:=fun a q=>
      if a∈actualCorrectedDetTouchingRowsJan02 P A V T cut r e then
        if selected a.1 a.2 then actualExplicitRawLQJan02 P Vr Tr v cut Qcopy a q else 0
      else A.rows.L a q }

/-- Same actual full selected Gram; local determinant's original
numerical leaf reads exactly the requested own-window principal
entries. At s=1 the literal copied table is the original T. -/
def actualCorrectedDetLocalRadialEnergyJan02
    (selected:ActualFirstSignedChannel432→InputRow (RegisteredFace N.val) (RegisteredBond M.val)→Bool)
    (e:Link N.val)(Vr:Config M.val)
    (Tr:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF Vr)
    (Aflat:Matrix Col Col ℝ):ℂ:=
  (actualFirstPhysicalDeterminantNegativeLog432
    (fullSelectedGram A.w
      (actualCorrectedDetRadialRowsJan02 P A V T v cut r Qcopy selected e Vr Tr))
    Aflat Win Win (.localPair e):ℂ)

/-- Actual Haar negative log at the radially scaled ORIGINAL
endpoint physical aAN norm. sinc² is even and positive on the
genuine protected support, including the exact value 1 at zero.
No s times a moving mean and no beta. -/
def actualCorrectedHaarRadialEnergyJan02(rad s:ℝ):ℂ:=
  ((-Real.log (actualOldOwnerHaarSincRatio432 (s*rad)):ℝ):ℂ)

def actualCorrectedRadialUnscaledMayerJan02
    (f:ℝ→ℂ)(outer:ℝ)(ζ:ℂ):ℂ:=
  if outer=0 then 0 else
    actualOldGradedShortMayer432 (actualOldUnscaledShortGrade432 f outer) ζ

theorem actualCorrectedRadialUnscaledMayerOneJan02
    (f:ℝ→ℂ)(outer:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)(h1:actualOldShortTaylor432 f 1=0):
    actualCorrectedRadialUnscaledMayerJan02 f outer 1=
      if outer=0 then 0 else Complex.exp (-(outer:ℂ)*f 1)-1:=by
  unfold actualCorrectedRadialUnscaledMayerJan02
  split
  · rfl
  · exact actualOldUnscaledShortMayerOne432 f outer h0 h1

/-- Long true determinant paths keep their complete original
resolved labels. Mark their original signed exponent once as
grade3, not a product of three Mayers. Numeric tail cap separate. -/
def actualCorrectedDetTailGradedMayerJan02
    (G Aflat:Matrix Col Col ℝ)(q:ActualFirstPhysicalDeterminantLabel432 (Link N.val))
    (ζ:ℂ):ℂ:=
  Complex.exp (-(ζ^3)*
    (actualFirstPhysicalDeterminantNegativeLog432 G Aflat Win Win q:ℂ))-1

theorem actualCorrectedDetTailGradedMayerOneJan02
    (G Aflat:Matrix Col Col ℝ)(q:ActualFirstPhysicalDeterminantLabel432 (Link N.val)):
    actualCorrectedDetTailGradedMayerJan02 (N:=N) P r G Aflat q 1=
      Complex.exp (-(actualFirstPhysicalDeterminantNegativeLog432 G Aflat Win Win q:ℂ))-1:=by
  simp [actualCorrectedDetTailGradedMayerJan02]

end
end Step17Source.Occupied.Marked
