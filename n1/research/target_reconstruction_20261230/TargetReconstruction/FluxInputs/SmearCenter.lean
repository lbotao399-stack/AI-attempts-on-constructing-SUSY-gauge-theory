import TargetReconstruction.FluxInputs.SmearTuples
import TargetReconstruction.FluxInputs.SmearProfile
import TargetReconstruction.VacuumSectors.FromWightmanData

namespace TargetReconstruction.Flux.Smear
open Complex Paper Donor Donor.Back Recon
noncomputable section

variable {k m : ℕ}

/-- Spatial imaginary parts as a Euclidean vector. -/
private def spaceIm (z : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun μ => (z μ.succ).im

/-- Neighbouring timelike differences give a timelike difference for every ordered pair. -/
private theorem pair_lt {z : Fin k → Fin 4 → ℂ} (hz : z ∈ LatticeGap.tube k)
    (i j : Fin k) (h : i < j) : ‖spaceIm (z j) - spaceIm (z i)‖ < (z j 0).im - (z i 0).im := by
  have step (p q : Fin k) (hp : p.val + 1 = q.val) :
      ‖spaceIm (z q) - spaceIm (z p)‖ < (z q 0).im - (z p 0).im := by
    obtain ⟨a, b⟩ := hz p q hp
    simp only [sub_im] at a b
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' a]
    simpa only [spaceIm, PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using b
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero => exact (Nat.not_lt_zero i.val h).elim
    | succ j ih =>
      have hj := step j.castSucc j.succ rfl
      rcases (show i ≤ j.castSucc from Nat.le_of_lt_succ (show i.val < j.val + 1 from h)).eq_or_lt with e | l
      · rwa [e]
      · refine (norm_sub_le_norm_sub_add_norm_sub _ (spaceIm (z j.castSucc)) _).trans_lt ?_
        linarith [ih l]

/-- The inverse permutation takes the donor tube into the target tube. -/
private theorem tube_back {z : Fin k → Fin 4 → ℂ} (hz : z ∈ LatticeGap.tube k) :
    (fun j => backC (z j)) ∈ Paper.tube k := by
  intro i j h
  have e := pair_lt hz i j h
  have a := (norm_nonneg _).trans_lt e
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' a] at e
  simp [spaceIm, Fin.sum_univ_three] at e
  simp [lorentzForm, metric, Fin.sum_univ_four, backC]
  constructor
  · linarith
  · linarith

/-- Bringing the middle point to the real slice leaves the outside points in the tube. -/
theorem real_mem {z : Z k} {w : Z m} (hz : z ∈ tubeP k) (hw : w ∈ tubeP m) (y : GoT.E4) :
    middle (Wedge.bra z) (up 0 y) w ∈ LatticeGap.tube (k+(m+1)) := by
  obtain ⟨δ,hd,v,hv,rfl⟩ := Pairing.exists_earlier hz
  have a : upAll (-δ) (pt v w δ y) ∈ LatticeGap.tube (k+(m+1)) :=
    shift_tube (pt_mem hv hw hd y) ((-δ : ℝ) * I)
  have e := shift_middle v w y 0 δ δ (-δ)
  rw [up_zero, zero_sub, neg_neg, add_neg_cancel, up_zero] at e
  exact e ▸ (show upAll (-δ) (middle (Wedge.bra v) (up δ y) (upAll δ w)) ∈
    LatticeGap.tube (k+(m+1)) from a)

/-- The common outside configuration for the two orders and the varied field. -/
def center (z : Z k) (w : Z m) (ε : ℝ) (y : Space) : Z (k+(m+1)) :=
  middle (fun i => backC (Wedge.bra (upAll (ε+ε) z) i))
    (backC (up 0 (toOld y))) (fun j => backC (upAll ε w j))

/-- The configuration is in the target tube even at zero spacing. -/
theorem center_mem {z : Z k} {w : Z m} (hz : z ∈ tubeP k) (hw : w ∈ tubeP m)
    {ε : ℝ} (he : 0 ≤ ε) (y : Space) : center z w ε y ∈ Paper.tube (k+(m+1)) := by
  rw [center, ← map_middle]
  exact tube_back (real_mem (shift_pos hz (add_nonneg he he)) (shift_pos hw he) _)

/-- The distinguished slot is exactly the real point of the test field. -/
theorem center_real (z : Z k) (w : Z m) (ε : ℝ) (y : Space) :
    center z w ε y (slot k m) = fun μ => (y μ : ℂ) := by
  rw [center, at_slot]
  funext μ
  fin_cases μ <;> simp [backC, up]

/-- Spacing and real position vary continuously in the common configuration. -/
theorem center_cont (z : Z k) (w : Z m) :
    Continuous (fun p : ℝ × Space => center z w p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => Fin.cases ?_ (fun j => ?_) i) i <;>
    refine continuous_pi fun μ => ?_ <;> fin_cases μ <;>
    simp [center, middle, backC, Wedge.bra, up, upAll] <;> fun_prop

/-- An event with a shifted time maps to the corresponding donor point. -/
theorem event_eq (ξ : X) (s a : ℝ) :
    event ξ (s + a * I) = backC (up a (toOld (join s ξ))) := by
  have ht : join s ξ 3 = s := Fin.snoc_last (α := fun _ => ℝ) s ξ
  funext μ
  refine Fin.lastCases ?_ (fun j => ?_) μ
  · rw [event, Fin.snoc_last]
    change _ = up a (toOld (join s ξ)) 0
    simp [up, ht]
  · rw [event, Fin.snoc_castSucc]
    fin_cases j <;> simp [backC, up, join, Fin.snoc]

end
end TargetReconstruction.Flux.Smear
