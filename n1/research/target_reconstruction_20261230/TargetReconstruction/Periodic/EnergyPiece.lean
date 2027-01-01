import TargetReconstruction.Periodic.EnergyOperator
import TargetReconstruction.Periodic.EnergySum

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
variable {n m : ℕ}

/-- Place the center at time zero, keeping enough room on either side. -/
theorem recenter {ε e : ℝ} (he : 0 < e) (he4 : 4*e ≤ ε) {g : Test} {y : Space}
    (hs : ∀ x ∈ tsupport g, |x 3| ≤ ε / 2)
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - y μ| ≤ e / 4) :
    ∃ (t : ℝ) (b : Space), 0 ≤ ε+t-e ∧ 0 ≤ ε-t-e ∧ b 3 = 0 ∧
      ∀ x ∈ tsupport (move (-t) g), ∀ μ, |x μ - b μ| ≤ e / 4 := by
  rcases (tsupport g).eq_empty_or_nonempty with hem | ⟨z,hz⟩
  · refine ⟨0, 0, by linarith, by linarith, rfl, fun x hx => ?_⟩
    rw [neg_zero, move_zero, hem] at hx
    exact False.elim hx
  have a := abs_le.mp (hs z hz)
  have b := abs_le.mp (hg z hz 3)
  refine ⟨-y 3, y - y 3 • e₃, by linarith [a.1,b.2], by linarith [a.2,b.1], ?_, fun x hx μ => ?_⟩
  · rw [PiLp.sub_apply, axis, sub_self]
  · have q := hg _ (move_supp hx) μ
    rw [PiLp.sub_apply, neg_neg] at q
    rw [PiLp.sub_apply]
    convert q using 2
    simp only [neg_smul, PiLp.neg_apply]; ring

/-- One insertion between the two translated families. -/
theorem piece_le (h : ValueLaws o G) (H : Bound o G) {ε e t : ℝ}
    (t1 : 0 ≤ ε+t-e) (t2 : 0 ≤ ε-t-e) (v : V) {g : Test} (hg : Small e (move (-t) g))
    {X : ℝ} (hX : 0 ≤ X)
    (hchain : ∀ u u' : Word V, Decreasing (u ++ u') → (∀ p ∈ u, ∀ x ∈ tsupport p.2, 0 < x 3) →
      (∀ p ∈ u', ∀ x ∈ tsupport p.2, x 3 < 0) →
      Grows X fun k => value G (u ++ chain o e v (move (-t) g) k ++ back (2 * k * e) u'))
    (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos V) (K : Fin m → Pos V) :
    ‖el G o ε v g c d F K‖ ≤ X * √(IP G o c c F F).re * √(IP G o d d K K).re := by
  let U := translate _ t1 ∘ F
  let W := translate _ t2 ∘ K
  let Z := op v hg ∘ W
  have eq : el G o ε v g c d F K = IP G o c d U Z := by
    unfold el IP
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    unfold ip
    rw [← val_back h (join_ordered (U i).2 (Z j).2) (t-e)]
    change _ = value G (back (t-e) (rf o (back (ε+t-e) (F i).1) ++
      (v, move e (move (-t) g)) :: back (2*e) (back (ε-t-e) (K j).1)))
    rw [back_append, rf_back, rf_back, back_back, show t-e + -(ε+t-e) = -ε by ring,
      back_cons, move_move, move_move, show t-e + e + -t = 0 by ring, move_zero,
      back_back, back_back, show t-e + 2*e + (ε-t-e) = ε by ring]
  rw [eq]
  have p := nonneg h c F
  have q := nonneg h d K
  have a := contract h H t1 c F
  have b := (op_le h v hg hchain d W).trans (mul_le_mul_of_nonneg_left (contract h H t2 d K) (sq_nonneg X))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt p, Real.sq_sqrt q]
  refine (cs_pair h c d U Z).2.trans ((mul_le_mul a b (nonneg h d Z) p).trans_eq ?_)
  ring

end Energy
end
end TargetReconstruction.Periodic
