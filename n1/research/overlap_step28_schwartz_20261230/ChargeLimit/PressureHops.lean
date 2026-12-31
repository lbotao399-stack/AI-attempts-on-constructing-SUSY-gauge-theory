import ChargeLimit.PressureBand
import ChargeLimit.PressureSteps

/-! Orthogonality of the eight directed contributions uses their
literal support, with the seam signs left in place. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open YM.CF YM.CF.Lat
variable (cut : Lattice N) (U : GaugeField N)

def directed (d : Direction) : FieldOp N :=
  let W := frame adjointHom U cut
  if d.2 then W.gamma d.1 * W.T d.1 else -(W.gamma d.1 * star (W.T d.1))

lemma directed_size (d : Direction) :
    size (directed cut U d) = Fintype.card (Component N) := by
  rcases d with ⟨i,(_|_)⟩
  · exact (negative _).trans (size_unit (spin_back_unit (frame adjointHom U cut) i))
  exact size_unit (spin_shift_unit (frame adjointHom U cut) i)

lemma directed_sum :
    (frame adjointHom U cut).H0 - star (frame adjointHom U cut).H0 =
      ∑ d, directed cut U d := by
  rw [skew_wilson,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,directed,Bool.false_eq_true,↓reduceIte,sub_eq_add_neg]

lemma spin_left {p q : Component N} {s : Lattice N} (A : Op SpinIdx) (B : FieldOp N)
    (hb : ∀ r : Component N, r.1 + s ≠ q.1 → B r q = 0) (h : p.1 + s ≠ q.1) :
    (spin N (Fin 3) A * B) p q = 0 := by
  rw [spin_is,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases he : p.1 = r.1
  · rw [hb r (by rwa [← he]),mul_zero]
  simp [onSpin,he]

lemma directed_zero (d : Direction) (p q : Component N)
    (h : p.1 + offset N d ≠ q.1) : directed cut U d p q = 0 := by
  rcases d with ⟨i,(_|_)⟩
  · change -(spin N (Fin 3) (gammaOp i) * star (shift adjointHom U cut i)) p q = 0
    rw [shift_is,neg_eq_zero]
    refine spin_left _ _ ?_ h
    intro r hr
    change star ((hopping cut U i) q r) = 0
    have hn : q.1 + unitStep i ≠ r.1 := by
      intro he
      apply hr
      change r.1 + -unitStep i = q.1
      rw [← he,add_neg_cancel_right]
    simp [hopping,hn]
  change (spin N (Fin 3) (gammaOp i) * shift adjointHom U cut i) p q = 0
  rw [shift_is]
  refine spin_left _ _ ?_ h
  intro r hr
  change r.1 + unitStep i ≠ q.1 at hr
  simp [hopping,hr]

theorem disjoint (hN : 3 ≤ N.val) (p q : Component N)
    {d e : Direction} (hd : directed cut U d p q ≠ 0) (he : directed cut U e p q ≠ 0) :
    d = e := by
  have h1 := not_not.mp (fun h => hd (directed_zero cut U d p q h))
  have h2 := not_not.mp (fun h => he (directed_zero cut U e p q h))
  exact offset_injective hN (add_left_cancel (h1.trans h2.symm))

end ChargeLimit.Pressure
