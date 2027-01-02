import AxialCopies.Chord
import OriginalActualNativeAxialWitnessGenerator851

/-! Slide one added edge through the prescribed positive tail. Only the squares in the literal curl list are used. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open ActualNativeAxialWitnessGenerator851
variable {δ : ℝ} (U : Config n)

theorem append_path (x : Site n) (p q : List (Fin 4)) :
    transport U x (p ++ q) = transport U x p * transport U (pathEnd x p) q := by
  induction p generalizing x with
  | nil => simp [transport,pathEnd]
  | cons i p ih => simp [transport,pathEnd,ih,mul_assoc]

open scoped Matrix.Norms.L2Operator

theorem slide (x : Site n) (j : Fin 4) (p : List (Fin 4))
    (test : ∀ f ∈ curlReads x j p, chord (face U f.1 f.2.1 f.2.2) ≤ δ) :
    distance (U (x,j)*transport U (advance x j) p)
      (transport U x p * U (pathEnd x p,j)) ≤ p.length*δ := by
  induction p generalizing x with
  | nil => simp [transport,pathEnd,distance]
  | cons i p ih =>
    have k : chord (face U x j i) ≤ δ := test (x,j,i) List.mem_cons_self
    have q := ih (advance x i) (fun f h => test f (List.mem_cons_of_mem _ h))
    simp only [transport,pathEnd,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,← mul_assoc,advance_comm x j i]
    refine (triangle _ ((U (x,i)*U (advance x i,j))*transport U (advance (advance x i) j) p)
      _).trans ?_
    rw [add_comm _ δ]
    refine add_le_add ((right _ _ _).trans ((interchange U x j i).le.trans k)) ?_
    rw [mul_assoc,mul_assoc]
    exact (left _ _ _).trans q

theorem prefix_slide (x : Site n) (j : Fin 4) (p q : List (Fin 4))
    (test : ∀ f ∈ curlReads (pathEnd x p) j q, chord (face U f.1 f.2.1 f.2.2) ≤ δ) :
    distance (transport U x (p++j::q))
      (transport U x (p++q)*U (pathEnd x (p++q),j)) ≤ q.length*δ := by
  rw [append_path,append_path,transport,pathEnd_append,mul_assoc]
  exact (left _ _ _).trans (slide U _ _ _ test)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.append_path
#print axioms XuGap.AxialCopies.slide
#print axioms XuGap.AxialCopies.prefix_slide
