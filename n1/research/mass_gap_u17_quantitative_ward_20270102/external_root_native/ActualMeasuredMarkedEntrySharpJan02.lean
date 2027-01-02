import ActualCorrectedExplicitGraphEnvelopeBoundJan02

/-! Same numbered measured Gin labels, retaining every curvature factor.
The numerical supplier must bound the actual loop holonomies, uniformly on
the actual selected compatible fields. No cancellation or reshaping. Source
candidate (not a native replay receipt). -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}

def actualMeasuredMarkedPriceJan02 {k:ℕ}{u:Paper.Lattice N}
    (δ:ℝ)(p:ExplicitMarkKey k u)(q:Fin k):ℝ :=
  if (p.2 q).val < (bubbleLoops
      ((actualBasedLinkLoop u (p.1 q)).length *
       (actualBasedLinkLoop u (p.1 q)).length)
      (actualBasedLinkLoop u (p.1 q))).1.length
    then δ else 1

theorem actualMeasuredMarkedPriceNonnegJan02 {k:ℕ}{u:Paper.Lattice N}
    (δ:ℝ)(hδ:0≤δ)(p:ExplicitMarkKey k u)(q:Fin k):
    0≤actualMeasuredMarkedPriceJan02 δ p q:=by
  unfold actualMeasuredMarkedPriceJan02
  split <;> positivity

theorem actualFiniteCurvatureTransportSharpEntryJan02 {k:ℕ}
    (B:(Fin k→Fin 3)→ActualColorBlock)(f:Fin k→Fin 3→ℂ)
    (cap:Fin k→ℝ)(hcap:∀q,0≤cap q)
    (U:ActualColorBlock)(ψ:ℂ)(hψ:‖ψ‖≤1)
    (hf:∀i c,‖f i c‖≤cap i)(hU:∀e d,‖U e d‖≤1)(c d:Fin 3):
    ‖ψ*((∑cs:Fin k→Fin 3,(∏q:Fin k,f q (cs q)) • B cs)*U) c d‖≤
      (∏q:Fin k,cap q)*(∑cs:Fin k→Fin 3,∑e:Fin 3,‖B cs c e‖):=by
  classical
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hψ).trans ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _≤∑e:Fin 3,‖(∑cs:Fin k→Fin 3,(∏q:Fin k,f q (cs q)) • B cs) c e‖:=
      Finset.sum_le_sum (fun e _=>mul_le_of_le_one_right (norm_nonneg _) (hU e d))
    _≤∑e:Fin 3,∑cs:Fin k→Fin 3,(∏q:Fin k,cap q)*‖B cs c e‖:=by
      apply Finset.sum_le_sum
      intro e _
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul,norm_prod]
      apply Finset.sum_le_sum
      intro cs _
      exact mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun q _=>norm_nonneg _) (fun q _=>hf q (cs q)))
        (norm_nonneg _)
    _=_:=by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]

variable (k:ℕ)(B:PhysicalRawDegreeRow N k)(U:Paper.GaugeField N)
variable (r:ActualStationaryLink N→List Read)
variable (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a δ:ℝ)
local notation "A"=>actualExplicitCanonicalDegreeBank k B U r referenceCut currentCut stride a

def actualExplicitMeasuredSharpDegreeEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  {A with coeff:=fun i j p c _=>
    (((∏q:Fin k,actualMeasuredMarkedPriceJan02 δ p q)*
      (∑colors:Fin k→Fin 3,∑e:Fin 3,‖B i j p.1 colors c e‖)):ℝ)}
 
def actualExplicitMeasuredSharpDegreeIsoJan02 :
    ActualOldColorPathLiftIso432 A
      (actualExplicitMeasuredSharpDegreeEnvelopeJan02 k B U r referenceCut currentCut stride a δ) :=
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

theorem actualExplicitMeasuredSharpDegreeDomJan02 (hδ:0≤δ)
    (hBubble:∀(i:SpinSite N)(p:ExplicitMarkKey k i.1)(q:Fin k)(e:Fin 3),
      (actualMeasuredMarkedPriceJan02 δ p q=δ) →
      |actualStationaryPaperCurvature
        (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) e|≤δ):
    ActualEntryDominatesJan02
      (actualExplicitMeasuredSharpDegreeIsoJan02 k B U r referenceCut currentCut stride a δ):=by
  intro i j p c d
  let route:=actualCandidateShortestRoute i.1 j.1
  let ψ:=actualOccupiedPaperAP currentCut i.1 route*actualOccupiedPaperAP referenceCut i.1 route
  have hψ:‖ψ‖≤1:=by simp [ψ,norm_mul,actualOldHistoryPaperAPNorm432]
  have hf (q:Fin k)(e:Fin 3):
      ‖(actualStationaryPaperCurvature
        (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) e:ℂ)‖≤
      actualMeasuredMarkedPriceJan02 δ p q:=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    by_cases h:actualMeasuredMarkedPriceJan02 δ p q=δ
    · rw [h]; exact hBubble i p q e h
    · have hx:actualMeasuredMarkedPriceJan02 δ p q=1:=by
        unfold actualMeasuredMarkedPriceJan02 at *
        split at h <;> simp_all
      rw [hx]
      exact actualOldStationaryPaperCurvatureBound432 _ e
  have hn:0≤(∏q:Fin k,actualMeasuredMarkedPriceJan02 δ p q)*
      (∑colors:Fin k→Fin 3,∑e:Fin 3,‖B i j p.1 colors c e‖):=
    mul_nonneg (Finset.prod_nonneg (fun q _=>actualMeasuredMarkedPriceNonnegJan02 δ hδ p q))
      (Finset.sum_nonneg (fun cs _=>Finset.sum_nonneg (fun e _=>norm_nonneg _)))
  have h:=actualFiniteCurvatureTransportSharpEntryJan02
    (fun cs=>(fun a b=>B i j p.1 cs a b):ActualColorBlock)
    (fun q e=>(actualStationaryPaperCurvature
      (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) e:ℂ))
    (actualMeasuredMarkedPriceJan02 δ p)
    (actualMeasuredMarkedPriceNonnegJan02 δ hδ p)
    (Paper.adjoint (actualOccupiedPaperTransport U i.1 route)) ψ hψ hf
    (actualOldHistoryPaperTransportEntryNorm432 U i.1 route) c d
  simpa [actualExplicitCanonicalDegreeBank,actualExplicitMeasuredSharpDegreeEnvelopeJan02,
    actualExplicitMeasuredSharpDegreeIsoJan02,route,ψ,Matrix.smul_apply,smul_eq_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] using h

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
