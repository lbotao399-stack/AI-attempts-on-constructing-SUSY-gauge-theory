import StripBound.Iteration

/-! Shift the center of the insertion, then contract both outer time translations. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
def middle (S : Schwinger) (o : Ops) (ε : ℝ) (p : Mark) (u v : Word) :=
  val S (bra o (slide 0 ε u) ++ p :: slide 0 ε v)

def through (S : Schwinger) (o : Ops) (F K : Packet) (ε : ℝ) (p : Mark) :=
  ∑ i, ∑ j, conj (F.weight i) * K.weight j * middle S o ε p (F.words i) (K.words j)

theorem middle_shift (q : Laws S G o) (hu : Positive u) (hv : Positive v)
    (g : Fits s p) (h : 0 ≤ t) (e : ε = s+t) :
    middle S o ε p u v =
      pairing S o (slide 0 t u) (advance s p (slide 0 t v)) := by
  have a := bridge_order (slide_positive hu h) (advance_positive g (slide_positive hv h)) o
  have z := common_shift q.pts q.trans a (axis 0 (-s))
  change val S (slide 0 (-s) (bra o (slide 0 t u) ++ advance s p (slide 0 t v))) = _ at z
  conv_lhs at z =>
    rw [advance,slide_append,slide_append,bra_time,slide_twice,slide_twice,
      slide_twice,slide_twice,neg_add_cancel,slide_zero,show -s+-t = -ε by linarith,
      show -s+2*s+t = ε by linarith,← bra_time,List.singleton_append]
  exact z

theorem through_shift (q : Laws S G o) (F K : Packet) (g : Fits s p)
    (h : 0 ≤ t) (e : ε = s+t) :
    through S o F K ε p = bracket S o (F.delay t h) ((K.delay t h).act g) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (conj (F.weight i) * K.weight j * ·)
    (middle_shift q (F.pos i) (K.pos j) g h e)

theorem central (q : Laws S G o) (c : Compatible G o θ)
    {g : Fits s p} (d : s ≤ ε) {X : ℝ} (hx : 0 < X)
    (cap : StageGrowth S o θ g (K.delay (ε-s) (sub_nonneg.mpr d)) X) (F : Packet) :
    ‖through S o F K ε p‖ ≤ X * √(square S o F) * √(square S o K) := by
  have h := sub_nonneg.mpr d
  rw [through_shift q F K g h (by ring)]
  have a := (stage_bound q c hx cap).trans
    (mul_le_mul_of_nonneg_right (contraction q K h) (sq_nonneg _))
  have e := (schwarz q _ _).trans (mul_le_mul (contraction q F h) a (square_pos q _) (square_pos q _))
  have z := Real.le_sqrt_of_sq_le e
  rw [Real.sqrt_mul (square_pos q _),Real.sqrt_mul (square_pos q _),Real.sqrt_sq hx.le] at z
  exact z.trans_eq (by ring)

#print axioms StripBound.middle
#print axioms StripBound.through
#print axioms StripBound.middle_shift
#print axioms StripBound.through_shift
#print axioms StripBound.central

end StripBound
end
