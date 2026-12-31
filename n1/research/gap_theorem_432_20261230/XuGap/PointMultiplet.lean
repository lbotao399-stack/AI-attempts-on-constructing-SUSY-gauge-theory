import XuGap.FirstDescent
import XuGap.RotationAlgebra

/-!
# From the real smears of §4 to the point actions of Appendix B.1

On each test separate the even and odd parts before taking the
supercommutator. Equality of these smears detects equality of fields.
The vacuum offset is integrated in the individual test, and c_X is
common. The special curl is imposed only in the normalization of §4.
-/

open scoped ComplexConjugate

noncomputable section

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D}
  {V τ : Type*} [AddCommGroup V] [Module ℂ V]

structure PointMultiplet (S : Superalgebra D) (V τ : Type*) [AddCommGroup V] [Module ℂ V] where
  fz : τ → FZ S
  cX : ℂ
  common : ∀ f, (fz f).cX = cX
  smear : τ → Bool → V →ₗ[ℂ] Module.End ℂ D
  detects : ∀ {u v}, (∀ f t, smear f t u = smear f t v) → u = v
  Q : Fin 2 → Module.End ℂ V
  bar : Fin 2 → Module.End ℂ V
  deriv : Fin 2 → Fin 2 → Module.End ℂ V
  hQ : ∀ f t i v, smear f t (Q i v) = S.undotted i (!t) (smear f (!t) v)
  hbar : ∀ f t i v, smear f t (bar i v) = S.dotted i (!t) (smear f (!t) v)
  hd : ∀ f t i k v, smear f t (deriv i k v) = S.deriv i k (smear f t v)
  J : Fin 2 → Fin 2 → V
  X : V
  Xstar : V
  Bstar : V
  hJ : ∀ f t i k, smear f t (J i k) = if t then 0 else (fz f).J i k
  hX : ∀ f t, smear f t X =
    if t then 0 else anomaly (fz f).cX (fz f).offset (fz f).scalar
  hStar : ∀ f t, smear f t Xstar =
    if t then 0 else anomaly (conj (fz f).cX) (conj (fz f).offset) (fz f).scalarStar
  hEven : ∀ f, smear f true Bstar = 0
  curl : ∀ f, (fz f).curl = S.dotted 1 false (smear f false Bstar)

variable (P : PointMultiplet S V τ)

theorem PointMultiplet.mixed (i j : Fin 2) (v : V) :
    P.bar j (P.Q i v) + P.Q i (P.bar j v) = (2:ℂ) • P.deriv i j v := by
  apply P.detects
  intro f t
  simp only [map_add, map_smul, P.hbar, P.hQ, Bool.not_not, P.hd]
  exact S.descent_mixed i j t _

theorem PointMultiplet.anomaly_eq (i : Fin 2) :
    P.bar 1 (P.J i 0) - P.bar 0 (P.J i 1) = P.Q i P.X := by
  apply P.detects
  intro f t
  cases t <;> simp only [map_sub, P.hbar, P.hQ, P.hX, P.hJ, Bool.not_true,
    Bool.not_false, if_true, Bool.false_eq_true, if_false, map_zero, sub_zero]
  exact (P.fz f).constraint i

theorem PointMultiplet.adj_eq (i : Fin 2) :
    P.Q 1 (P.J 0 i) - P.Q 0 (P.J 1 i) = P.bar i P.Xstar := by
  apply P.detects
  intro f t
  cases t <;> simp only [map_sub, P.hbar, P.hQ, P.hStar, P.hJ, Bool.not_true,
    Bool.not_false, if_true, Bool.false_eq_true, if_false, map_zero, sub_zero]
  exact (P.fz f).conjugate i

theorem PointMultiplet.curl_eq :
    P.deriv 1 0 (P.bar 0 (P.J 0 0)) - P.deriv 0 0 (P.bar 0 (P.J 1 0)) =
      P.bar 1 ((-2 * P.cX) • P.Bstar) := by
  apply P.detects
  intro f t
  cases t <;> simp only [map_sub, P.hbar, P.hd, P.hJ, map_smul, P.hEven, Bool.not_true,
    Bool.not_false, if_true, Bool.false_eq_true, if_false, map_zero, sub_zero, smul_zero]
  have h : (-2 * (P.fz f).cX) * (P.fz f).c₁ = 1 := by
    rw [mul_comm, mul_left_comm, FZ.scalar_factor]
    norm_num
  rw [← P.curl, ← P.common f, FZ.curl, FZ.a, FZ.a, map_smul, map_smul]
  simp only [smul_sub, smul_smul, h, one_smul]

/-- The identities used in the flux calculation follow for the same
charges and the same current on all smears. -/
def PointMultiplet.fields : RotationFields V where
  Q := P.Q
  q := P.bar 1
  q' := P.bar 0
  p := fun i => P.deriv i 0
  d := fun i => P.deriv i 1
  j := fun i => P.J i 0
  l := fun i => P.J i 1
  X := P.X
  Xstar := P.Xstar
  B := (-2 * P.cX) • P.Bstar
  QQ i j v := by
    apply P.detects
    intro f t
    simp only [map_add, P.hQ, Bool.not_not, map_zero]
    exact S.descent_undotted i j t _
  qq' v := by
    apply P.detects
    intro f t
    simp only [map_add, P.hbar, Bool.not_not, map_zero]
    exact S.descent_dotted 1 0 t _
  sq v := by
    apply P.detects
    intro f t
    simp only [P.hbar, Bool.not_not, map_zero]
    exact S.dotted_square 0 t _
  qQ i v := P.mixed i 1 v
  q'Q i v := P.mixed i 0 v
  Qp i k v := by
    apply P.detects
    intro f t
    simp only [P.hQ, P.hd, S.undotted_deriv]
  qp i v := by
    apply P.detects
    intro f t
    simp only [P.hbar, P.hd, S.dotted_deriv]
  dQ i k v := by
    apply P.detects
    intro f t
    simp only [P.hQ, P.hd, S.undotted_deriv]
  chiral := by
    apply P.detects
    intro f t
    cases t <;> simp only [P.hbar, P.hX, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, map_zero]
    rw [anomaly, map_add, map_smul, map_smul, FZ.dotted_scalar]
    simp only [Superalgebra.dotted, rotatedAction_one, smul_zero, add_zero]
  anomaly := P.anomaly_eq
  adj_j := P.adj_eq 0
  adj_l := P.adj_eq 1
  special := P.curl_eq

end XuGap
