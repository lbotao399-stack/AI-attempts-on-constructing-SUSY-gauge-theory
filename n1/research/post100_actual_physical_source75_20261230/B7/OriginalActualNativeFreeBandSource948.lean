import OriginalActualCovariantFreeDefectPrice948
import OriginalActualNativePermPath948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeBandSource948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeSignedPathStokes948 ActualNativeNonabelianPathStokes948
open ActualNativePathEdit948 ActualNativeAdjointChord948
open OriginalActualCompletePathMatrix948 OriginalActualCovariantFreeDefect948
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

/-- Bounded actual native chord also for genuine winding comparisons.
No smallness of a toron is used. -/
theorem chord_le_three (u v : SU2) : chord u v ≤ 3 := by
  have h := chord_right u v v⁻¹
  rw [mul_inv_cancel] at h
  rw [← h,fundChord_one]
  let s := (fundamental (u*v⁻¹) 0 0).re
  have hn := XuGap.ActualSU2HaarU01.unitary_entry_norm (u*v⁻¹).val 0 0
  change ‖fundamental (u*v⁻¹) 0 0‖ ≤ 1 at hn
  have hs : |s|≤1 := le_trans (Complex.abs_re_le_norm _) hn
  have hsl : -1 ≤ s := (abs_le.mp hs).1
  have hsu : s ≤ 1 := (abs_le.mp hs).2
  change Real.sqrt (4*(1-s)) ≤ 3
  have hp : 0≤4*(1-s) := by linarith
  nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (4*(1-s))]

variable {n : ℕ} [NeZero n] {k : Type}

/-- Free numerical table with literal true signed fine paths and their
actual starting and ending spatial anchor (spin labels are carried by k).
All whole paths remain separate occurrences, and the AP sign is already
part of the original numerical coefficient in W. -/
structure NativeFreePaths (n : ℕ) [NeZero n] (k : Type) where
  W : PathMatrix k k
  site : k → Site n
  path : ∀ i j, W.Path i j → List Step
  endpoint : ∀ i j p, endSigned (site i) (path i j p)=site j

def nativeCovariant (A : NativeFreePaths n k) (U : Config n) : CovariantPaths k where
  numerical := A.W
  transport i j p := signedTransport U (A.site i) (A.path i j p)

variable [Fintype k]

/-- The actual free pair uses ordered concatenation at its true intermediate
anchor, not a reconstructed gauge product chosen after taking norms. -/
def pairNative (A : NativeFreePaths n k) : NativeFreePaths n k where
  W := mulPath A.W A.W
  site := A.site
  path i j p := A.path i p.1 p.2.1 ++ A.path p.1 j p.2.2
  endpoint i j p := by
    rw [endSigned_append,A.endpoint,A.endpoint]

theorem nativePairTransport (A : NativeFreePaths n k) (U : Config n)
    (i j : k) (p : (pairNative A).W.Path i j) :
    (covariantMul (nativeCovariant A U) (nativeCovariant A U)).transport i j p =
      (nativeCovariant (pairNative A) U).transport i j p := by
  simp only [covariantMul,nativeCovariant,pairNative,signedTransport_append,A.endpoint]

omit [Fintype k] in
/-- A prescribed actual common endpoint comparison path. Genuine
nonmatching lifted displacement receives the bounded winding branch. -/
def routePrice (p q : List Step) (δ : ℝ) : ℝ := by
  classical
  exact if SameLift p q then ((p.length+2*q.length:ℕ):ℝ)^2*δ else 3

omit [Fintype k] in
theorem routePrice_bound (U : Config n) (x : Site n) (p q : List Step) (δ : ℝ)
    (hδ : 0 ≤ δ) (hweak : ∀ x i j, ‖plaquette U x i j-1‖≤δ) :
    chord (signedTransport U x p) (signedTransport U x q) ≤ routePrice p q δ := by
  classical
  unfold routePrice
  split
  · exact sameLiftChord U x p q ‹SameLift p q› δ hδ hweak
  · exact chord_le_three _ _

omit [Fintype k] in
def nativeMoment (A : NativeFreePaths n k) (Q : k → k → List Step)
    (δ : ℝ) (i j : k) : ℝ := by
  letI := A.W.finite i j
  exact ∑ p, ‖A.W.coef i j p‖ * A.W.weight i j p * routePrice (A.path i j p) (Q i j) δ

omit [Fintype k] in
theorem nativeMoment_bound (A : NativeFreePaths n k) (Q : k → k → List Step)
    (U : Config n) (δ : ℝ) (hδ : 0 ≤ δ) (hweak : ∀ x i j, ‖plaquette U x i j-1‖≤δ)
    (i j : k) :
    chordPrice (nativeCovariant A U) (fun i j => signedTransport U (A.site i) (Q i j)) i j ≤
      nativeMoment A Q δ i j := by
  letI := A.W.finite i j
  simp only [chordPrice,nativeCovariant,nativeMoment]
  exact Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
    (routePrice_bound U (A.site i) _ _ δ hδ hweak)
    (mul_nonneg (norm_nonneg _) (A.W.weight_nonneg _ _ _)))

theorem pairMoment_bound (A : NativeFreePaths n k) (Q : k → k → List Step)
    (U : Config n) (δ : ℝ) (hδ : 0 ≤ δ) (hweak : ∀ x i j, ‖plaquette U x i j-1‖≤δ)
    (i j : k) :
    chordPrice (covariantMul (nativeCovariant A U) (nativeCovariant A U))
      (fun i j => signedTransport U (A.site i) (Q i j)) i j ≤
      nativeMoment (pairNative A) Q δ i j := by
  letI := (pairNative A).W.finite i j
  have h := nativeMoment_bound (pairNative A) Q U δ hδ hweak i j
  unfold chordPrice at h ⊢
  have he : (∑ p : (pairNative A).W.Path i j, ‖(pairNative A).W.coef i j p‖ *
      (pairNative A).W.weight i j p * chord
        ((covariantMul (nativeCovariant A U) (nativeCovariant A U)).transport i j p)
        (signedTransport U (A.site i) (Q i j))) =
      ∑ p : (pairNative A).W.Path i j, ‖(pairNative A).W.coef i j p‖ *
        (pairNative A).W.weight i j p * chord
          ((nativeCovariant (pairNative A) U).transport i j p)
          (signedTransport U (A.site i) (Q i j)) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [nativePairTransport]
  exact he.le.trans h

/-- Actual positive complete native band source from the original
coefficient path-length moments on a globally weak REPAIRED pair.
There is no independent grouped defect or inverse norm hypothesis.
The original full numerical moment rows, actual native paths and weak
physical plaquette cap are named and remain genuine suppliers. -/
theorem nativeBand_source [DecidableEq k] (A : NativeFreePaths n k) (Q : k → k → List Step)
    (U : Config n) (δ b : ℝ) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hsmall : 6*b<1)
    (hweak : ∀ x i j, ‖plaquette U x i j-1‖≤δ)
    (hrow : ∀ i, ∑ j, nativeMoment (pairNative A) Q δ i j≤b)
    (hcol : ∀ j, ∑ i, nativeMoment (pairNative A) Q δ i j≤b)
    (N : ℕ) :
    let W := nativeCovariant A U
    let R := fun i j => signedTransport U (A.site i) (Q i j)
    PathBoth (powerSeriesPath bandCoeff (groupedDifference (covariantMul W W) R) N) (1/(1-6*b)) := by
  dsimp only
  apply groupedBandPath _ _ b hb hsmall
  · intro i
    exact (Finset.sum_le_sum (fun j _ => pairMoment_bound A Q U δ hδ hweak i j)).trans (hrow i)
  · intro j
    exact (Finset.sum_le_sum (fun i _ => pairMoment_bound A Q U δ hδ hweak i j)).trans (hcol j)

end
end XuGap.OriginalActualNativeFreeBandSource948
#print axioms XuGap.OriginalActualNativeFreeBandSource948.nativePairTransport
#print axioms XuGap.OriginalActualNativeFreeBandSource948.routePrice_bound
#print axioms XuGap.OriginalActualNativeFreeBandSource948.nativeMoment_bound
#print axioms XuGap.OriginalActualNativeFreeBandSource948.pairMoment_bound
#print axioms XuGap.OriginalActualNativeFreeBandSource948.nativeBand_source
