import TargetReconstruction.FluxInputs.SmearCenter

namespace TargetReconstruction.Flux.Smear
open Complex Paper Donor Donor.Back Recon
noncomputable section

variable {k m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The donor family is holomorphic, shift invariant and represents the target continuation. -/
structure Data (T : Theory V) (W : Family V) : Prop where
  diff : ∀ n v, DifferentiableOn ℂ (W n v) (LatticeGap.tube n)
  shift : ∀ n v p, p ∈ LatticeGap.tube n → ∀ d, W n v (upAll d p) = W n v p
  eq : ∀ n (v : Fin n → V) p, T.continued v p = W n v (fun i => toOldC (p i))

/-- Coordinate conversion cancels on both lists and both middle points. -/
theorem convert_two (l : Z k) (p q : Fin 4 → ℂ) (r : Z m) :
    (fun i => toOldC (middle (fun j => backC (l j)) (backC p)
      (Fin.cons (backC q) (fun j => backC (r j))) i)) =
    middle l p (Fin.cons q r) := by
  rw [map_middle]
  simp only [toOld_back]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [toOld_back]

variable {T : Theory V} {W : Family V} (d : Data T W)
  (l : Fin k → V) (r : Fin m → V) (J v : V)
  {z : Z k} {w : Z m} (hz : z ∈ tubeP k) (hw : w ∈ tubeP m)
  {ε : ℝ} (he : 0 < ε)
include d hz hw he

omit [AddCommGroup V] [Module ℂ V] in
/-- Moving the field to real time in the first order puts the current at negative imaginary time. -/
theorem match_left (y : Space) (ξ : X) (s : ℝ) :
    leftOf T J (slot k m) (middle l v r) (center z w ε y) (event ξ (s - ε * I)) =
      pair W l r J v z (upAll ε w) ε (toOld (join s ξ)) (toOld y) := by
  rw [show (s : ℂ) - ε * I = s + ((-ε : ℝ) : ℂ) * I by push_cast; ring,
    event_eq, leftOf, center, insert_left, insert_left, d.eq]
  refine (congrArg (W _ (middle l J (Fin.cons v r))) (convert_two (Wedge.bra (upAll (ε+ε) z))
    (up (-ε) (toOld (join s ξ))) (up 0 (toOld y)) (upAll ε w))).trans ?_
  rw [pair,
    ← d.shift _ _ _ (Wedge.pt2_tube hz (shift_pos hw he.le) he _ _) (-(ε+ε))]
  have e := shift_pair z w (toOld (join s ξ)) (toOld y) 0 ε ε (-(ε+ε))
  rw [up_zero, zero_sub, neg_neg, add_neg_cancel, show ε + -(ε+ε) = -ε by ring,
    show ε+ε+ε + -(ε+ε) = ε by ring] at e
  rw [e]

/-- In the reversed order the identical outside configuration has the current at positive height. -/
theorem match_right (o : Ops V) (y : Space) (ξ : X) (s : ℝ) :
    rightOf o T J (slot k m) (middle l v r) (center z w ε y) (event ξ (s + ε * I)) =
      pair W l r (o.par v) J (upAll ε z) w ε (toOld y) (toOld (join s ξ)) := by
  rw [event_eq, rightOf, at_slot, update_slot, center, insert_right, insert_right, d.eq]
  refine (congrArg (W _ (middle l (o.par v) (Fin.cons J r))) (convert_two (Wedge.bra (upAll (ε+ε) z))
    (up 0 (toOld y)) (up ε (toOld (join s ξ))) (upAll ε w))).trans ?_
  rw [pair, ← d.shift _ _ _ (Wedge.pt2_tube (shift_pos hz he.le) hw he _ _) (-ε)]
  have e := shift_pair z w (toOld y) (toOld (join s ξ)) ε 0 ε (-ε)
  rw [up_zero, sub_neg_eq_add, add_neg_cancel, add_zero, show ε+ε + -ε = ε by ring] at e
  rw [e]

omit [AddCommGroup V] [Module ℂ V] in
/-- The same common configuration evaluates the one-field integrand. -/
theorem match_single (y : Space) :
    T.continued (middle l v r) (center z w ε y) =
      single W l r v (upAll ε z) (upAll ε w) ε (toOld y) := by
  rw [d.eq, center, map_middle]
  simp only [toOld_back]
  rw [single, ← d.shift _ _ _ (pt_mem (shift_pos hz he.le) (shift_pos hw he.le) he _) (-ε),
    pt, upAll_upAll, shift_middle, sub_neg_eq_add, add_neg_cancel, show ε+ε + -ε = ε by ring]

end
end TargetReconstruction.Flux.Smear
