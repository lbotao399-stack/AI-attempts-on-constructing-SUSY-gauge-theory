import ActualExplicitStationaryMeasuredChronologyJan02

/-! Split actual measured raw derivative at each degree. The generated
source omits exactly the prior coefficient at that degree, preserving
the real same lower out graph (the full first fitted state at degree 2).
The complement is the actual difference, not an independently chosen
historical array. The genuine rectangular flat derivative identity
is still necessary to identify this difference with the free-end curl
transfer. Source-only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
noncomputable section
variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)

def actualOmitRawMeasuredDegreeJan02 (k:Fin 2)(G:ExplicitGraphState N):
    ExplicitGraphState N:=
  G.map fun g=>⟨g.cut,
    (if k=0 then fun _ _ _ _ _ _=>0 else g.first),
    (if k=1 then fun _ _ _ _ _ _=>0 else g.second)⟩

def actualGeneratedMeasuredFirstJan02 :PhysicalRawDegreeRow M 1 :=
  measuredFirst T (actualOmitRawMeasuredDegreeJan02 0 prior)

def actualGeneratedMeasuredSecondJan02 :PhysicalRawDegreeRow M 2 :=
  fun i j args colors c e =>
    (1/2:ℂ)*fderiv ℝ (fun B : FirstStationaryPotential M =>
      fderiv ℝ (fun D : FirstStationaryPotential M =>
        (actualExplicitStationaryGraphSource T
          (actualOmitRawMeasuredDegreeJan02 1 prior)
          (firstState T prior) D).signed (i,c) (j,e))
        B (actualPhysicalBasis (args 0,colors 0)))
      0 (actualPhysicalBasis (args 1,colors 1))

def actualInheritedMeasuredFirstJan02 :PhysicalRawDegreeRow M 1 :=
  fun i j args colors c e =>
    measuredFirst T prior i j args colors c e -
      actualGeneratedMeasuredFirstJan02 T prior i j args colors c e

def actualInheritedMeasuredSecondJan02 :PhysicalRawDegreeRow M 2 :=
  fun i j args colors c e =>
    measuredSecond T prior i j args colors c e -
      actualGeneratedMeasuredSecondJan02 T prior i j args colors c e

theorem actualMeasuredFirstGeneratedInheritedJan02(i j:SpinSite M)
    (args:Fin 1→ActualStationaryLink M)(colors:Fin 1→Fin 3)(c e:Fin 3):
    measuredFirst T prior i j args colors c e=
      actualGeneratedMeasuredFirstJan02 T prior i j args colors c e+
      actualInheritedMeasuredFirstJan02 T prior i j args colors c e:=by
  unfold actualInheritedMeasuredFirstJan02
  ring

theorem actualMeasuredSecondGeneratedInheritedJan02(i j:SpinSite M)
    (args:Fin 2→ActualStationaryLink M)(colors:Fin 2→Fin 3)(c e:Fin 3):
    measuredSecond T prior i j args colors c e=
      actualGeneratedMeasuredSecondJan02 T prior i j args colors c e+
      actualInheritedMeasuredSecondJan02 T prior i j args colors c e:=by
  unfold actualInheritedMeasuredSecondJan02
  ring

/-- Bare measured state has zero actual inherited difference, irrespective
of the nontrivial generated bare curvature. -/
theorem actualBareInheritedMeasuredFirstZeroJan02:
    actualInheritedMeasuredFirstJan02 T none=0:=by
  funext i j args colors c e
  simp [actualInheritedMeasuredFirstJan02,actualGeneratedMeasuredFirstJan02,
    actualOmitRawMeasuredDegreeJan02]

theorem actualBareInheritedMeasuredSecondZeroJan02:
    actualInheritedMeasuredSecondJan02 T none=0:=by
  funext i j args colors c e
  simp [actualInheritedMeasuredSecondJan02,actualGeneratedMeasuredSecondJan02,
    actualOmitRawMeasuredDegreeJan02,measuredSecond]

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
