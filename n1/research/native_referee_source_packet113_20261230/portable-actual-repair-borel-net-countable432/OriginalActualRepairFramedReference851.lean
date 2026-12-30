import OriginalActualRepairReferenceGenerated851
import Mathlib.Tactic

/-! Original Repair(1) uses its one auxiliary site-frame outcome,
runs the genuine finite cell repair in that frame, and undoes it.
The actual same raw link returns on passing cells; the coarse
reference curvature cap is unchanged. No independent Haar factors. -/
namespace XuGap.ActualRepairFramedReference851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualRepairedGaugeFrame851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualRepairReferenceGenerated851 ActualRepairCompatiblePair851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))

def framedReference (U:Config n)(f:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  gaugeFrame f (generatedReference C (gaugeFrame (fun x=>(f x)⁻¹) U) a R rank net K)

theorem framedReferenceCap (U:Config n)(f:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C (gaugeFrame (fun x=>(f x)⁻¹) U) c a→
      (∀c',rank c'<rank c → passes C (repairedReference C (gaugeFrame (fun x=>(f x)⁻¹) U) a g) c' (R (rank c')))→
      ∃v∈net c,boundaryFit C (repairedReference C (gaugeFrame (fun x=>(f x)⁻¹) U) a g) c v (R (rank c)))
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (framedReference C U f a R rank net K) x j i)≤η:=by
  unfold framedReference
  rw [gaugeFramePlaquetteChord]
  exact generatedReferenceCap C _ a R ha hR rank net hRank hGeom K hK η hη x j i

theorem framedReferencePassingRaw (U:Config n)(f:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)(c:Cell)
    (h:passes C (gaugeFrame (fun x=>(f x)⁻¹) U) c a)
    (e:Link n)(he:e∈C.closure c):
    framedReference C U f a R rank net K e=U e:=by
  unfold framedReference
  change f e.1*generatedReference C (gaugeFrame (fun x=>(f x)⁻¹) U) a R rank net K e*
    (f (advance e.1 e.2))⁻¹=U e
  rw [generatedReferencePassingRaw C _ a R rank net K c h e he]
  unfold gaugeFrame
  group

theorem passGaugeInvariant (U:Config n)(f:Site n→SU2)(c:Cell)(a:ℝ):
    passes C (gaugeFrame f U) c a ↔ passes C U c a:=by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨fun x=>g x*f x,?_⟩
    intro e he
    have h:=hg e he
    unfold gaugeFrame at h
    change chord ((g e.1*f e.1)*U e*(g (advance e.1 e.2)*f (advance e.1 e.2))⁻¹)≤a
    convert h using 2; group
  · rintro ⟨g,hg⟩
    refine ⟨fun x=>g x*(f x)⁻¹,?_⟩
    intro e he
    have h:=hg e he
    unfold gaugeFrame
    convert h using 2; group

end
end XuGap.ActualRepairFramedReference851
#print axioms XuGap.ActualRepairFramedReference851.framedReferenceCap
#print axioms XuGap.ActualRepairFramedReference851.framedReferencePassingRaw
#print axioms XuGap.ActualRepairFramedReference851.passGaugeInvariant
