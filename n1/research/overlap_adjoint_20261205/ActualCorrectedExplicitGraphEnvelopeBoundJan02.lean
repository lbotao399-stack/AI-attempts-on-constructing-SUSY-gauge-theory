import ActualCorrectedPositiveEntryDominanceJan02
import ActualCorrectedMeasuredGraphPathEnvelopeJan02
import ActualOldStationaryPhysicalCurvatureValuePrice432

/-! Actual projected measured graph entrywise compact envelope.
All finite color sums at a single actual path are priced before
modulus; no norm of the signed path sum. Source-only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}

theorem actualFiniteCurvatureTransportEntryJan02 {k:ℕ}
    (B:(Fin k→Fin 3)→ActualColorBlock)(f:Fin k→Fin 3→ℂ)
    (U:ActualColorBlock)(ψ:ℂ)(hψ:‖ψ‖≤1)
    (hf:∀i c,‖f i c‖≤1)(hU:∀e d,‖U e d‖≤1)(c d:Fin 3):
    ‖ψ*((∑cs:Fin k→Fin 3,(∏q:Fin k,f q (cs q)) • B cs)*U) c d‖≤
      ∑cs:Fin k→Fin 3,∑e:Fin 3,‖B cs c e‖ := by
  classical
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hψ).trans ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _≤∑e:Fin 3,‖(∑cs:Fin k→Fin 3,(∏q:Fin k,f q (cs q)) • B cs) c e‖:=
      Finset.sum_le_sum (fun e _=>mul_le_of_le_one_right (norm_nonneg _) (hU e d))
    _≤∑e:Fin 3,∑cs:Fin k→Fin 3,‖B cs c e‖:=by
      apply Finset.sum_le_sum
      intro e _
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul,norm_prod]
      apply Finset.sum_le_sum
      intro cs _
      have hh:∏q:Fin k,‖f q (cs q)‖≤1:=by
        calc
          _≤∏q:Fin k,(1:ℝ):=Finset.prod_le_prod (fun q _=>norm_nonneg _)
            (fun q _=>hf q (cs q))
          _=1:=by simp
      exact mul_le_of_le_one_left (norm_nonneg _) hh
    _=_:=Finset.sum_comm

variable (k:ℕ)(B:PhysicalRawDegreeRow N k)(U:Paper.GaugeField N)
variable (r:ActualStationaryLink N→List Read)
variable (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
local notation "A"=>actualExplicitCanonicalDegreeBank k B U r referenceCut currentCut stride a
local notation "P"=>actualExplicitDegreeEntryEnvelopeJan02 k B U r referenceCut currentCut stride a

def actualExplicitDegreeEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432 A P :=
  ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

theorem actualExplicitDegreeEntryDomJan02 :
    ActualEntryDominatesJan02
      (actualExplicitDegreeEnvelopeIsoJan02 k B U r referenceCut currentCut stride a):=by
  intro i j p c d
  let route:=actualCandidateShortestRoute i.1 j.1
  let ψ:=actualOccupiedPaperAP currentCut i.1 route*actualOccupiedPaperAP referenceCut i.1 route
  have hψ:‖ψ‖≤1:=by
    simp [ψ,norm_mul,actualOldHistoryPaperAPNorm432]
  have h:=actualFiniteCurvatureTransportEntryJan02
    (fun cs=>(fun a b=>B i j p.1 cs a b):ActualColorBlock)
    (fun q c=>(actualStationaryPaperCurvature
      (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) c:ℂ))
    (Paper.adjoint (actualOccupiedPaperTransport U i.1 route)) ψ hψ
    (fun q e=>by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact actualOldStationaryPaperCurvatureBound432 _ e)
    (actualOldHistoryPaperTransportEntryNorm432 U i.1 route) c d
  simpa [actualExplicitCanonicalDegreeBank,actualExplicitDegreeEntryEnvelopeJan02,
    actualExplicitDegreeEnvelopeIsoJan02,route,ψ,Matrix.smul_apply,smul_eq_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] using h

def actualExplicitGraphChannelEnvelopeIsoJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldColorPathLiftIso432
      (actualStationaryGraphChannelPush g t A)
      (actualStationaryGraphChannelPush g t B).labelledEntryAbsJan02 := by
  unfold actualStationaryGraphChannelPush
  split
  · exact actualColorEnvelopeAbsIsoJan02
      (actualColorSpinSpatialLiftIsoJan02
        ((actualColorSpinRealityAverageLiftIsoJan02 u).adj.scale (-1) (-1)) g t)
  · exact actualColorEnvelopeAbsIsoJan02
      (actualColorSpinSpatialLiftIsoJan02 (actualColorSpinRealityAverageLiftIsoJan02 u) g t)

theorem actualExplicitGraphChannelEnvelopeDomJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualEntryDominatesJan02 (actualExplicitGraphChannelEnvelopeIsoJan02 u g t):=by
  unfold actualExplicitGraphChannelEnvelopeIsoJan02
  split
  · exact actualEntryDomAbsJan02 _ (actualEntryDomSpinSpatialJan02 _
      (actualEntryDomScaleJan02 _ (actualEntryDomAdjJan02 _
        (actualEntryDomSpinRealityAverageJan02 u h)) _ _ le_rfl) g t)
  · exact actualEntryDomAbsJan02 _ (actualEntryDomSpinSpatialJan02 _
      (actualEntryDomSpinRealityAverageJan02 u h) g t)

def actualExplicitPhysicalGraphEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualExplicitPhysicalGraphAverage k U r referenceCut currentCut stride a B)
      (actualExplicitPhysicalGraphEntryEnvelopeJan02 k B U r referenceCut currentCut stride a) :=
  let u:=fun (t:Paper.Lattice N)(g:ActualStationaryHChannel)=>
    actualExplicitGraphChannelEnvelopeIsoJan02
      (actualExplicitDegreeEnvelopeIsoJan02 k B
        (actualStationaryHPullField g t U)
        (r∘actualStationaryHPositiveRead g t) referenceCut
        (actualOldSignedPhysicalPulledCut432 g t currentCut) stride a) g t
  ⟨fun i j=>Equiv.sigmaCongrRight (fun t=>Equiv.sigmaCongrRight (fun g=>(u t g).shape i j)),
    fun i j p=>(u p.1 p.2.1).lift i j p.2.2⟩

theorem actualExplicitPhysicalGraphEnvelopeDomJan02 :
    ActualEntryDominatesJan02
      (actualExplicitPhysicalGraphEnvelopeIsoJan02 k B U r referenceCut currentCut stride a):=by
  intro i j p c d
  rcases p with ⟨t,g,p⟩
  simp only [actualExplicitPhysicalGraphAverage,actualExplicitPhysicalGraphEntryEnvelopeJan02,
    actualExplicitPhysicalGraphEnvelopeIsoJan02,Equiv.sigmaCongrRight_apply,Matrix.smul_apply,
    smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (actualExplicitGraphChannelEnvelopeDomJan02 _
      (actualExplicitDegreeEntryDomJan02 k B (actualStationaryHPullField g t U)
        (r∘actualStationaryHPositiveRead g t) referenceCut
        (actualOldSignedPhysicalPulledCut432 g t currentCut) stride a) g t i j p c d)
    (norm_nonneg _)

def actualExplicitGraphEnvelopeIsoJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualOldColorPathLiftIso432 (explicitGraphBank G U cut r stride a)
      (explicitGraphEntryEnvelopeJan02 G U cut r stride a) :=by
  cases G with
  | none=>exact ActualOldColorPathLiftIso432.refl _
  | some g=>exact (actualExplicitPhysicalGraphEnvelopeIsoJan02 1
      (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a).add
      (actualExplicitPhysicalGraphEnvelopeIsoJan02 2
        (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a)

theorem actualExplicitGraphEnvelopeDomJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualEntryDominatesJan02 (actualExplicitGraphEnvelopeIsoJan02 G U r cut stride a):=by
  cases G with
  | none=>intro i j p;exact Empty.elim p
  | some g=>exact actualEntryDomAddJan02 _ _
      (actualExplicitPhysicalGraphEnvelopeDomJan02 1
        (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a)
      (actualExplicitPhysicalGraphEnvelopeDomJan02 2
        (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a)

def actualExplicitIncomingEnvelopeIsoJan02 (G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(a:ℝ):
    ActualOldColorPathLiftIso432 (explicitIncomingBank G s U cut r a)
      (explicitIncomingGraphEntryEnvelopeJan02 G s U cut r a) :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let u:=actualExplicitGraphEnvelopeIsoJan02 G (fun e=>U (e.1+c,e.2))
    (fun e=>r (e.1+c,e.2)) (cut-c) 1 a
  ⟨fun i j=>u.shape (i.1-c,i.2) (j.1-c,j.2),fun i j p=>u.lift _ _ p⟩

theorem actualExplicitIncomingEnvelopeDomJan02 (G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(a:ℝ):
    ActualEntryDominatesJan02 (actualExplicitIncomingEnvelopeIsoJan02 G s U r cut a):=by
  intro i j p c d
  let sh:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  exact actualExplicitGraphEnvelopeDomJan02 G (fun e=>U (e.1+sh,e.2))
    (fun e=>r (e.1+sh,e.2)) (cut-sh) 1 a
    (i.1-sh,i.2) (j.1-sh,j.2) p c d

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
