import ActualOldNativeStationarySignedIout432
import OriginalActualGeneratedSeedGeometry851

/-! Old stationary scalar root averaging: the actual finite native
periodic site is Fin 4 → ZMod N. Signed permutations on the universal
cover commute with reduction, and inverse affine translation at a fixed
output root reindexes the entire physical period exactly once. The
measured historical H-channel source must still be attached to this
literal coefficient formula; no independently selected scalar fit. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N : ℕ} [NeZero N]

def actualOldNativeSignedSiteEquiv432 (p : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) :
    NativeSite N ≃ NativeSite N where
  toFun z i := if b i then -(z (p i)) else z (p i)
  invFun z i := if b (p.symm i) then -(z (p.symm i)) else z (p.symm i)
  left_inv z := by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases h : b (p.symm i) <;> simp [h]
  right_inv z := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases h : b i <;> simp [h]

theorem actualOldNativeSignedLiftReduce432 (p : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool)
    (z : LiftVector) :
    actualOldNativeSignedSiteEquiv432 (N := N) p b (fun i => (z i : ZMod N)) =
      fun i => ((actualOldNativeSignedLiftEquiv432 p b z i : ℤ) : ZMod N) := by
  funext i
  change (if b i then -(z (p i) : ZMod N) else (z (p i) : ZMod N)) =
    ((if b i then -(z (p i)) else z (p i) : ℤ) : ZMod N)
  cases h : b i <;> simp [h]

def actualOldNativeStationaryRootInverse432 (p : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool)
    (x : NativeSite N) : NativeSite N ≃ NativeSite N where
  toFun t := (actualOldNativeSignedSiteEquiv432 p b).symm (x - t)
  invFun y := x - actualOldNativeSignedSiteEquiv432 p b y
  left_inv t := by simp
  right_inv y := by simp

theorem actualOldNativeStationaryRootReindex432 (p : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool)
    (x : NativeSite N) (f : NativeSite N → ℝ) :
    (1 / (Fintype.card (NativeSite N) : ℝ)) *
        ∑ t : NativeSite N, f (actualOldNativeStationaryRootInverse432 p b x t) =
      (1 / (Fintype.card (NativeSite N) : ℝ)) * ∑ t : NativeSite N, f t := by
  rw [(actualOldNativeStationaryRootInverse432 p b x).sum_comp f]

def actualOldNativeStationaryRootAverage432
    (T : NativeSite N → LiftVector → HistTwo → HistTwo → ℝ)
    (z : LiftVector) (I J : HistTwo) : ℝ :=
  (1 / (Fintype.card (NativeSite N) : ℝ)) * ∑ t : NativeSite N, T t z I J

def actualOldNativeStationaryRootChannel432
    (T : NativeSite N → LiftVector → HistTwo → HistTwo → ℝ)
    (x : NativeSite N) (z : LiftVector) (I J : HistTwo) : ℝ :=
  (1/24 : ℝ) * ∑ p : Equiv.Perm (Fin 4),
    actualOldNativePlaneOrientation432 p I * actualOldNativePlaneOrientation432 p J *
    ((1/16 : ℝ) * ∑ b : Fin 4 → Bool,
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p I) : ℝ) *
      (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p J) : ℝ) *
      ((1 / (Fintype.card (NativeSite N) : ℝ)) *
        ∑ t : NativeSite N, T (actualOldNativeStationaryRootInverse432 p b x t)
          (actualOldNativeSignedLiftEquiv432 p b z)
          (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J)))

theorem actualOldNativeStationaryRootChannelEq432
    (T : NativeSite N → LiftVector → HistTwo → HistTwo → ℝ)
    (x : NativeSite N) :
    actualOldNativeStationaryRootChannel432 T x =
      actualOldNativeStationarySignedLiftRout432 (actualOldNativeStationaryRootAverage432 T) := by
  funext z I J
  unfold actualOldNativeStationaryRootChannel432 actualOldNativeStationarySignedLiftRout432
    actualOldNativeStationaryRootAverage432
  apply congrArg (fun u : ℝ => (1/24 : ℝ) * u)
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun u : ℝ =>
    actualOldNativePlaneOrientation432 p I * actualOldNativePlaneOrientation432 p J * ((1/16 : ℝ) * u))
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (fun u : ℝ =>
    (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p I) : ℝ) *
    (actualOldNativePlaneSign432 b (actualOldNativePlanePermutation432 p J) : ℝ) * u)
  exact actualOldNativeStationaryRootReindex432 p b x (fun t =>
    T t (actualOldNativeSignedLiftEquiv432 p b z)
          (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p J))

theorem actualOldNativeStationaryRootAverageAbs432
    (T : NativeSite N → LiftVector → HistTwo → HistTwo → ℝ)
    (hT : ∀ t I J, Summable (fun z => |T t z I J|)) (I J : HistTwo) :
    Summable (fun z => |actualOldNativeStationaryRootAverage432 T z I J|) := by
  unfold actualOldNativeStationaryRootAverage432
  simp only [abs_mul]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => Finset.abs_sum_le_sum_abs _ _)
  exact summable_sum (fun t _ => hT t I J)

theorem actualOldNativeStationaryRootIoutZero432
    (J : ℕ) (steps : List ActualOrdinaryHistoryStep)
    (hAd : ActualHistUniformAdmission432 J steps) (hJ : 1 ≤ J)
    (κmin : ℝ) (hmin : 0 < κmin) (hκ : ∀ s ∈ steps, κmin ≤ s.κ)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (T : NativeSite N → LiftVector → HistTwo → HistTwo → ℝ)
    (hT : ∀ t I J, Summable (fun z => |T t z I J|))
    (x : NativeSite N) (i0 i j : HistTwo) :
    Summable (fun z => actualOldNativeStationaryIoutCoeff432 steps σ
      (actualOldNativeStationaryRootChannel432 T x) i0 z i j) ∧
      (∑' z, actualOldNativeStationaryIoutCoeff432 steps σ
        (actualOldNativeStationaryRootChannel432 T x) i0 z i j) = 0 := by
  rw [actualOldNativeStationaryRootChannelEq432]
  exact actualOldNativeStationarySignedIoutZero432 J steps hAd hJ κmin hmin hκ σ hσ
    (actualOldNativeStationaryRootAverage432 T) (actualOldNativeStationaryRootAverageAbs432 T hT) i0 i j

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedLiftReduce432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryRootChannelEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryRootIoutZero432
