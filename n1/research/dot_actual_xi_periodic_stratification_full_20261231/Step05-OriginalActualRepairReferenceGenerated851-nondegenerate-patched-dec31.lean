import OriginalActualRepairReferenceSchedule851
import OriginalActualRepairCompatiblePair851
import Mathlib.Tactic

/-! Original actual chosen reference field from the bounded-dimension
ordered repair passes. The genuine finite net boundary extension
supplies its local choices. Uniform whole-field curvature bound and
the passing-cell raw equality are derived, then consumed by the
actual all-array auxiliary pair. -/
namespace XuGap.ActualRepairReferenceGenerated851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairCompatiblePair851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem actualCellFitPlaquette (C:CellComplex (n:=n) (Cell:=Cell))
    (V:Config n)(R:ℝ)(x:Site n)(j i:Fin 4)(hR:0≤R)
    (h:passes C V (C.faceCell x j i) R):
    chord (plaquetteGroup V x j i)≤4*R:=by
  by_cases hji:j=i
  · subst i
    rw [actualRepairDegeneratePlaquetteChord]
    positivity
  obtain ⟨f,hf⟩:=h
  rcases C.faceWhole x j i hji with ⟨h1,h2,h3,h4⟩
  have h1':chord (gaugeFrame f V (x,j))≤R:=hf _ h1
  have h2':chord (gaugeFrame f V (advance x j,i))≤R:=hf _ h2
  have h3':chord (gaugeFrame f V (advance x i,j))≤R:=hf _ h3
  have h4':chord (gaugeFrame f V (x,i))≤R:=hf _ h4
  rw [←gaugeFramePlaquetteChord f]
  unfold plaquetteGroup
  let A:=gaugeFrame f V (x,j)
  let B:=gaugeFrame f V (advance x j,i)
  let D:=gaugeFrame f V (advance x i,j)
  let E:=gaugeFrame f V (x,i)
  change chord (A*B*D⁻¹*E⁻¹)≤4*R
  have hAB:=nativeChordMul A B
  have hABD:=nativeChordMul (A*B) D⁻¹
  have hABDE:=nativeChordMul (A*B*D⁻¹) E⁻¹
  rw [chordInv] at hABD hABDE
  change chord A≤R at h1'
  change chord B≤R at h2'
  change chord D≤R at h3'
  change chord E≤R at h4'
  linarith

variable (C:CellComplex (n:=n) (Cell:=Cell))

def generatedReference (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  repairedReference C U a (scheduleFrames C U a R rank net K)

theorem generatedReferenceCap (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (generatedReference C U a R rank net K) x j i)≤η:=by
  let c:=C.faceCell x j i
  have hc:=hK c
  have hfit:=scheduleFitThrough C U a R ha hR rank net hRank hGeom K c hc
  have hp:=actualCellFitPlaquette C (generatedReference C U a R rank net K) (R (rank c)) x j i (hR (rank c)) hfit
  exact hp.trans (hη _ hc)

theorem generatedReferencePassingRaw (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ)(c:Cell)(h:passes C U c a)
    (e:Link n)(he:e∈C.closure c):generatedReference C U a R rank net K e=U e:=by
  exact passingCellRaw C U a _ c h e he

-- Actual fine pair over the generated coarse reference, with exact
-- same held finite cell instructions, rank list and net choices.
variable {nf:ℕ}[NeZero nf]

theorem generatedCompatiblePlaquette (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f∈net c,boundaryFit C (repairedReference C U a g) c f (R (rank c)))
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)(hη0:0≤η)
    (L:ℕ)(hn:nf=L*n)(V:Config nf)(g:Site nf→SU2)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)(x:Site nf)(j i:Fin 4)(hne:j≠i):
    chord (plaquetteGroup (repairedFine L (generatedReference C U a R rank net K) V g d0 χ) x j i)≤η+8*d0:=by
  refine repairedFinePlaquette L hn _ V g η d0 hη0 hd χ hχ ?_ x j i hne
  intro y j' i' _
  exact generatedReferenceCap C U a R ha hR rank net hRank hGeom K hK η hη y j' i'

end
end XuGap.ActualRepairReferenceGenerated851
#print axioms XuGap.ActualRepairReferenceGenerated851.actualCellFitPlaquette
#print axioms XuGap.ActualRepairReferenceGenerated851.generatedReferenceCap
#print axioms XuGap.ActualRepairReferenceGenerated851.generatedReferencePassingRaw
#print axioms XuGap.ActualRepairReferenceGenerated851.generatedCompatiblePlaquette
