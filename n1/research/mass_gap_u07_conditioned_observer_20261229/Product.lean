import PairObserver.Read
import SeaVariation

/-! Simultaneous replacement along an arbitrary Wick pattern, with one distinct pair of heights per edge. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Finset
variable {F : Fine n →ₗ[ℂ] Fine n} {A S : ℝ}
open Overlap.SeaMass
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  {W : ℝ}

def readError (U : Config n) (H : Op n) (F : Fine n →ₗ[ℂ] Fine n)
    (v w : ι → Slot n → ℂ) (t : Finset τ)
    (cell : (ι → Bands U × Bands U) → τ) (u : (ι → Bands U × Bands U) → ℂ) :=
  resolved univ t cell u (fun i => line U H (v i) (w i))
    (fun i => line U H (read F (v i)) (read F (w i)))

def wordCost (m A S W a : ℝ) (I : Finset L) (d : ℕ) :=
  W * ((d : ℝ) * (6*A*S*a) * (26*S*rough m I)^(d-1))

include ha in
theorem Catalog.read_word (hf : Readable U B m A F) (hA : 0 ≤ A)
    (I : Finset L) (hi : 0 < p I) (v w : ι → Slot n → ℂ) (hS : 0 ≤ S)
    (hs : ∀ i, rowSize (v i) * rowSize (w i) ≤ S)
    (t : Finset τ) (cell : (ι → Bands U × Bands U) → τ)
    (u : (ι → Bands U × Bands U) → ℂ)
    (hc : ∀ f, cell f ∈ t) (hW : 0 ≤ W) (hw : ∀ f, ‖u f‖ ≤ W) :
    readError U (C.cell I) F v w t cell u ≤
      wordCost m A S W (C.price I) I (Fintype.card ι) := by
  refine (resolution_cost _ _ _ _ _ _ W (fun i _ => hc i) (fun i _ => hw i)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hW
  have he := C.rough_pos I
  refine (all_assignments _ _ _ (show 0 ≤ 26*S*rough m I by positivity)
    (fun j => C.both_lines ha hf I hi (v j) (w j) (hs j))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (sum_le_sum fun i _ => C.read_line ha hf hA I hi (v i) (w i) (hs i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

#print axioms PairObserver.readError
#print axioms PairObserver.wordCost
#print axioms PairObserver.Catalog.read_word

end PairObserver
end
