import XuGap.MeanSpin

/-!
# Selecting the even primitive for a derivative of weight one

The argument works for any such linear translation, including the
contracted momentum of a null polarization.
-/
noncomputable section
namespace XuGap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {D : DottedSpin V W} {q : Module.End ℂ V}

theorem PointBoost.translation_primitive (B : PointBoost q)
    {z : W} (g : DottedFrame D z q) (v : V) (d : Module.End ℂ V) (U : V)
    (h : ∃ X, U = d (g.Y v) + q X)
    (hu : B.Weight (3/2) U) (ho : B.parity U = -U)
    (hy : B.Weight (1/2) (g.Y v)) (he : B.parity (g.Y v) = -g.Y v)
    (hd : ∀ t x, B.act t (d x) =
      (Real.exp t : ℂ) • d (B.act t x))
    (hp : ∀ x, B.parity (d x) = d (B.parity x)) :
    ∃ X, U = d (D.fundamental v z) + q X + d (g.higher v) ∧
      B.Weight 2 X ∧ B.parity X = X := by
  obtain ⟨x,hx⟩ := h
  have eq : q x = U - d (g.Y v) := by rw [hx, add_sub_cancel_left]
  have hw : B.Weight (3/2) (q x) := by
    intro t
    rw [eq, map_sub, hu, hd, hy, map_smul, smul_smul, ← Complex.ofReal_mul,
      ← Real.exp_add, show t + t*(1/2) = t*(3/2) by ring, smul_sub]
  have hodd : B.parity (q x) = -q x := by
    rw [eq, map_sub, ho, hp, he, map_neg]
    abel
  obtain ⟨X,hX,hB,hP⟩ := B.select x hw hodd
  refine ⟨X, ?_, hB, hP⟩
  rw [hX, hx, g.split, map_add]
  abel

#print axioms XuGap.PointBoost.translation_primitive

end XuGap
