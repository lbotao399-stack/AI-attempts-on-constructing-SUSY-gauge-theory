import Step05ActualNativeOriginalProjectionCover432
import Step05ActualNativeOriginalProjectionOrigin432

/-! Literal actual occupied regular cover sum at local momentum zero.
No finite AP lattice zero eigenmode is introduced. Exact identity of
all numbered matrix entries of the same old projection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped BigOperators

theorem rawTopNativeOriginalProjectionCoverOrigin432(J:ℕ):
    ∃η B:ℝ,0<η∧0<B∧∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      1<actualOldOrdinarySpinWidthLiteral432 (s::tail)→∀i j:Fin 4,
      (∀z:LiftVector,‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖≤
        B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      HasSum (fun z:LiftVector=>rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z)
        (((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432)) i j):=by
  obtain ⟨η,B,hη,hB,h⟩:=rawTopNativeOriginalProjectionCover432 J
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd hm hodd hM i j
  obtain ⟨hPrice,hAbs,hSum⟩:=h s tail hJ hAd hm hodd hM i j
  let p0:ActualPhysicalClosedMomentum432:=⟨0,fun a=>by change -Real.pi≤(0:ℝ)∧(0:ℝ)≤Real.pi; constructor<;>linarith [Real.pi_pos]⟩
  have hs:=hSum p0
  have h0:(fun a:Fin 4=>(p0.val a:ℂ))=(0:HistMomentum):=by funext a;simp [p0]
  rw [h0,rawTopNativeOriginalProjectionChiralOrigin432] at hs
  refine ⟨hPrice,?_⟩
  convert hs using 1
  funext z
  simp [p0,dotLift]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalProjectionCoverOrigin432
