import ChargeLimit.Polarization
import ChargeLimit.BatchLimit

/-! A single Weyl entry of each nested action, tested on the original
fields, forces all entries once the vacuum charge obstruction vanishes.
The right side is scaled by a free complex number so the argument also
covers the homogeneous system. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical

variable {T : QuantumTheory} {W : IsWightman T} {z y : ℂ} {c : conserved T z y}
  {Q S : Charge T} {t : ℂ}

lemma mixed_momentum (W : IsWightman T) (t : ℂ) (α β : Fin 2) (u v : T.domain) :
    momentumForm T (t • mixedWeight α β) u v = t * Frames.matrixP T u v α β := by
  rw [Frames.matrixP_apply,← momentumForm_mixed (base W)]
  simp only [momentumForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem LimitPair.all_mixed (D : WordDomain W) (p : LimitPair (kin W) c Q S)
    (h : ClosureLaw (direct c 0) (opposite (kin W) c 0) (t • mixedWeight 0 0))
    (α β : Fin 2) :
    CompactClosure (kin W) (direct c α) (opposite (kin W) c β) (t • mixedWeight α β) := by
  have he (u v : T.domain) : Frames.cross Q S u v 0 0 = t * Frames.matrixP T u v 0 0 :=
    ((p.plus 0).algebra (p.minus 0) W D h u v).trans (mixed_momentum W t 0 0 _ _)
  apply (p.plus α).necessary (W:=W) (p.minus β)
  intro u v
  rw [mixed_momentum W]
  exact congrArg (fun M : Frames.Pauli.M => M α β) (Frames.from_mixed D p he u v)

theorem LimitPair.all_pure (D : WordDomain W) (p : LimitPair (kin W) c Q S)
    (h : ClosureLaw (direct c 0) (direct c 0) 0) (α β : Fin 2) :
    CompactClosure (kin W) (direct c α) (direct c β) 0 := by
  have he (u v : T.domain) : Frames.same Q S u v 0 0 = 0 :=
    ((p.plus 0).algebra (p.plus 0) W D h u v).trans (by simp [momentumForm])
  apply (p.plus α).necessary (W:=W) (p.plus β)
  intro u v
  have hz : momentumForm T 0 u v = 0 := by simp [momentumForm]
  rw [hz]
  exact congrArg (fun M : Frames.Pauli.M => M α β) (Frames.from_same D p he u v)

namespace TestFamily
variable (B : TestFamily)

lemma component_law (D : WordDomain W) (J K : Current T) (k : Fin 4 → ℂ)
    (h : ∀ p, B.pairTest (kin W) (J.J standard) (K.J standard) k p) :
    ClosureLaw J K k :=
  CompactClosure.extend D ((finite_double_iff _ J K k).mp (B.double W J K k h))

lemma component_test (J K : Current T) (k : Fin 4 → ℂ) (h : CompactClosure (kin W) J K k) :
    ∀ p, B.pairTest (kin W) (J.J standard) (K.J standard) k p :=
  B.pair_of_finite ((finite_double_iff _ J K k).mpr h)

theorem mixed_component (D : WordDomain W) (p : LimitPair (kin W) c Q S)
    (h : ∀ q, B.pairTest (kin W) (leftTest T z y 0) (rightTest T z y 0) (t • mixedWeight 0 0) q)
    (α β : Fin 2) :
    ∀ q, B.pairTest (kin W) (leftTest T z y α) (rightTest T z y β) (t • mixedWeight α β) q :=
  B.component_test (W:=W) (direct c α) (opposite (kin W) c β) _
    (p.all_mixed D (t:=t) (B.component_law D (direct c 0) (opposite (kin W) c 0) _ h) α β)

theorem pure_component (D : WordDomain W) (p : LimitPair (kin W) c Q S)
    (h : ∀ q, B.pairTest (kin W) (leftTest T z y 0) (leftTest T z y 0) 0 q)
    (α β : Fin 2) :
    ∀ q, B.pairTest (kin W) (leftTest T z y α) (leftTest T z y β) 0 q :=
  B.component_test (W:=W) (direct c α) (direct c β) _
    (p.all_pure D (B.component_law D (direct c 0) (direct c 0) _ h) α β)

end TestFamily
end ChargeLimit.Physical
