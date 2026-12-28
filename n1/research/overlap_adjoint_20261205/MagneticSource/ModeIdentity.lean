import ModeInvert

/-!
# Ordered second resolvent identity and its operator bound
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

theorem resolvent_link {A B G H : SpinOp} (a : G*A = 1) (b : B*H = 1) :
    G*(A-B)*H = H-G := by
  rw [mul_sub,a,sub_mul,one_mul,mul_assoc,b,mul_one]

theorem resolvent_center {A B C G H J : SpinOp} (a : G*A = 1) (b : B*H = 1) (c : C*J = 1) :
    (H-G)+(J-G) = G*((A-B)+(A-C))*G +
      G*(A-B)*(G*(A-B)*H) + G*(A-C)*(G*(A-C)*J) := by
  rw [resolvent_link a b,resolvent_link a c,mul_add,add_mul,mul_sub (G*(A-B)),
    mul_sub (G*(A-C)),resolvent_link a b,resolvent_link a c]
  abel

theorem resolvent_norm {A B C G H J : SpinOp} (a : G*A = 1) (b : B*H = 1) (c : C*J = 1)
    {d t : ℝ} (u : ‖A-B‖ ≤ d) (v : ‖A-C‖ ≤ d) (w : ‖(A-B)+(A-C)‖ ≤ t) :
    ‖(G-H)+(G-J)‖ ≤ ‖G‖^2*t + ‖G‖^2*d^2*(‖H‖+‖J‖) := by
  have p := (norm_nonneg _).trans u
  have l (X Y : SpinOp) (e : ‖X‖ ≤ d) :
      ‖G*X*(G*X*Y)‖ ≤ ‖G‖^2*d^2*‖Y‖ := by
    have z := (norm_mul_le G X).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_mul z ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right z (norm_nonneg Y))) (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  have k : ‖G*((A-B)+(A-C))*G‖ ≤ ‖G‖^2*t := by
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left w (norm_nonneg G))) (norm_nonneg G)).trans_eq (by ring))
  rw [←norm_neg,neg_add,neg_sub,neg_sub,resolvent_center a b c,mul_add (‖G‖^2*d^2),←add_assoc (‖G‖^2*t)]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add k (l _ _ u))) (l _ _ v))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.resolvent_link
#print axioms XuGap.MagneticGrid.resolvent_center
#print axioms XuGap.MagneticGrid.resolvent_norm
