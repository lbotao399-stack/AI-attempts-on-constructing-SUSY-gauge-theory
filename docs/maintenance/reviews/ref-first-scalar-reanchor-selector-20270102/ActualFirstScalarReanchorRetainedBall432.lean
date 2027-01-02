import ActualFirstNativeReanchorLocalChain432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
import ActualOldNativeWeakPhysicalGeometry432

/-! Exact true original raw retained selector already includes
the complete local swept face ball. No new reads or new
weak predicate for the raw scalar transport. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def firstScalarLocalPlane (i j:Fin 4)(h:i<j):HistTwo :=
  ⟨{i,j},Finset.card_pair (ne_of_lt h)⟩

theorem firstScalarLocalPlaneAxes(i j:Fin 4)(h:i<j):
    orderedFaceAxis (firstScalarLocalPlane i j h) 0=i ∧
      orderedFaceAxis (firstScalarLocalPlane i j h) 1=j:=by
  constructor
  · simp [orderedFaceAxis,firstScalarLocalPlane,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,firstScalarLocalPlane,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

theorem firstScalarLocalFaceDistance (p:RegisteredFace n)(y:Site n)(i j:Fin 4)(h:i<j):
    registeredFaceDistance p (y,firstScalarLocalPlane i j h)=
      (nativeSupDist (toNativeSite p.1) (toNativeSite y):ℝ):=by
  unfold registeredFaceDistance
  rw [actualOldNativeWeakSupSymm432]

theorem firstScalarLocalSelectorContains (p:RegisteredFace n)(y:Site n)
    (i j:Fin 4)(h:i<j)(D:ℕ)(t rsel:ℝ)(ht:0≤t)(hr:0<rsel)
    (hy:nativeSupDist (toNativeSite p.1) (toNativeSite y)≤D)
    (hsmall:t*Real.exp ((D:ℝ)/rsel)<2):
    (y,firstScalarLocalPlane i j h)∈
      actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p:=by
  unfold actualOldRelevantSelectorFaces432
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [firstScalarLocalFaceDistance]
  have hdiv: (nativeSupDist (toNativeSite p.1) (toNativeSite y):ℝ)/rsel≤(D:ℝ)/rsel :=
    div_le_div_of_nonneg_right (by exact_mod_cast hy) hr.le
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) ht).trans_lt hsmall

theorem firstScalarLocalSelectorPositiveWeak (U:Config n)(p:RegisteredFace n)
    (t rsel:ℝ)(ht:0≤t)(hr:0<rsel)
    (hkeep:actualOldNativeEllKeep432 U t rsel p=true)
    (D:ℕ)(y:Site n)(hy:nativeSupDist (toNativeSite p.1) (toNativeSite y)≤D)
    (i j:Fin 4)(h:i<j):
    chord (plaquetteGroup U y i j)≤t*Real.exp ((D:ℝ)/rsel):=by
  have hAll:∀ q:RegisteredFace n,
      chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤
        t*Real.exp (registeredFaceDistance p q/rsel):=
    (retained_iff _ _ _ _ _).mp hkeep
  have h0:=hAll (y,firstScalarLocalPlane i j h)
  rw [(firstScalarLocalPlaneAxes i j h).1,(firstScalarLocalPlaneAxes i j h).2,
    firstScalarLocalFaceDistance] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hy) hr.le)) ht)

/-- The literal original pair's selector biUnion already contains
all four positive stored face links for each bounded lower swept
corner (with canonical positive plane). -/
theorem firstScalarLocalReadInOriginalPair (p:RegisteredFace n)(y:Site n)
    (u v:ActualOldNativeEllColumn432)(i j:Fin 4)(h:i<j)(D:ℕ)(t rsel:ℝ)
    (ht:0≤t)(hr:0<rsel)(hy:nativeSupDist (toNativeSite p.1) (toNativeSite y)≤D)
    (hsmall:t*Real.exp ((D:ℝ)/rsel)<2):
    actualOldNativeEllFaceRead432 (y,firstScalarLocalPlane i j h) ⊆
      actualOldNativeEllPairRead432 t rsel p u v:=by
  intro e he
  have hq:=firstScalarLocalSelectorContains p y i j h D t rsel ht hr hy hsmall
  have h0: e∈(actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p).biUnion
      actualOldNativeEllFaceRead432 :=Finset.mem_biUnion.mpr ⟨_,hq,he⟩
  unfold actualOldNativeEllPairRead432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h0)))

end Step17Source.Occupied.Marked.OlderReferenceFirst
