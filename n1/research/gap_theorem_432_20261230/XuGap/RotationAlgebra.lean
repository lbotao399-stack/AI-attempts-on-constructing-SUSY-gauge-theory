import Mathlib

/-!
# Left rotation on the local multiplet, Xu Appendix B.1

V is the graded vector space of point fields. Each charge is the
linear action on that space, with the graded signs already included.
The mixed brackets use the phase of WeylActions. π below can be any
linear map annihilating q-exact fields. It need not commute with Q.
-/

noncomputable section

namespace XuGap

/-- Physical field identities before testing or passing to cohomology.
The representative B for the curl of q' j includes the factor −2 c_X. -/
structure RotationFields (V : Type*) [AddCommGroup V] [Module ℂ V] where
  Q : Fin 2 → Module.End ℂ V
  q : Module.End ℂ V
  q' : Module.End ℂ V
  p : Fin 2 → Module.End ℂ V
  d : Fin 2 → Module.End ℂ V
  j : Fin 2 → V
  l : Fin 2 → V
  X : V
  Xstar : V
  B : V
  QQ : ∀ i k v, Q i (Q k v) + Q k (Q i v) = 0
  qq' : ∀ v, q (q' v) + q' (q v) = 0
  sq : ∀ v, q' (q' v) = 0
  qQ : ∀ i v, q (Q i v) + Q i (q v) = (2:ℂ) • d i v
  q'Q : ∀ i v, q' (Q i v) + Q i (q' v) = (2:ℂ) • p i v
  Qp : ∀ i k v, Q i (p k v) = p k (Q i v)
  qp : ∀ i v, q (p i v) = p i (q v)
  dQ : ∀ i k v, d i (Q k v) = Q k (d i v)
  chiral : q' X = 0
  anomaly : ∀ i, q (j i) - q' (l i) = Q i X
  adj_j : Q 1 (j 0) - Q 0 (j 1) = q' Xstar
  adj_l : Q 1 (l 0) - Q 0 (l 1) = q Xstar
  special : p 1 (q' (j 0)) - p 0 (q' (j 1)) = q B

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (R : RotationFields V) (π : V →ₗ[ℂ] W) (hq : ∀ v, π (R.q v) = 0)

include hq

end XuGap
