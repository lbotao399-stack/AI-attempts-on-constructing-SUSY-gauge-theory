import ChargeLimit.VacuumMaps

/-! A weak image depends only on the polynomial as an operator on
the dense domain. All exact linear relations there are inherited. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T}

def polynomial (T : QuantumTheory) : Formal →ₗ[ℂ] Op T :=
  Finsupp.linearCombination ℂ (product T)

@[simp] lemma polynomial_ket (T : QuantumTheory) (w : Word) :
    polynomial T (ket w) = product T w := by simp [polynomial,ket]

lemma polynomial_prepend (l : Paper.Field) (f : Test) (v : Formal) :
    polynomial T (prepend l f v) = T.field l f * polynomial T v := by
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => simp only [map_add,ih,ik,mul_add]
  | hs z w => simp only [map_smul,prepend_ket,polynomial_ket,product,mul_smul_comm]

lemma polynomial_back (w : Word) (v : Formal) :
    polynomial T (back w v) = reverseProduct T w * polynomial T v := by
  induction w generalizing v with
  | nil => simp [GNS.back,reverseProduct]
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    simp only [GNS.back,reverseProduct,Module.End.mul_apply,ih,reverseField,LinearMap.sum_apply,
      LinearMap.smul_apply,map_sum,map_smul,polynomial_prepend,dagger,mul_assoc,
      Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]

lemma unique_adj (W : SectorBase T) {A B D : Op T} (ha : Adj A B) (hd : Adj A D) : B = D := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  apply (domain_dense W).eq_of_inner_left ℂ
  exact fun q hq => (ha p ⟨q,hq⟩).trans (hd p ⟨q,hq⟩).symm

namespace Family
variable (F : Family W)

lemma on_formal (v : Formal) : ∃ D, Adj (polynomial T v) D ∧
    ∀ x : Fixed W, Image D x (F.lift v x) := by
  induction v using atom_induction with
  | hz =>
    rw [map_zero,map_zero]
    exact ⟨0,Adj.zero T,fun x p => by simp⟩
  | ha u v ih ik =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ik
    rw [map_add,map_add]
    refine ⟨_,hA.add hB,fun x p => ?_⟩
    rw [add_apply,inner_add_left,ha x p,hb x p,LinearMap.add_apply,Submodule.coe_add,inner_add_right]
  | hs z w =>
    rw [map_smul,map_smul,polynomial_ket,lift_ket]
    refine ⟨_,(product_adj (kinBase W) w).smul z,fun x p => ?_⟩
    rw [smul_apply,inner_smul_left,F.image w x p,LinearMap.smul_apply,
      Submodule.coe_smul,inner_smul_right,starRingEnd_apply]

lemma lift_image {v : Formal} {D : Op T} (ha : Adj (polynomial T v) D) (x : Fixed W) :
    Image D x (F.lift v x) := by
  obtain ⟨_,hb,h⟩ := F.on_formal v
  exact unique_adj W hb ha ▸ h x

lemma relation {u v : Formal} (h : polynomial T u = polynomial T v) :
    F.lift u = F.lift v := by
  obtain ⟨D,ha,hi⟩ := F.on_formal u
  rw [h] at ha
  exact ContinuousLinearMap.ext fun x => (hi x).unique W (F.lift_image ha x)

lemma slot (a b : Word) (l : Paper.Field) (f g : Test) (z : ℂ) :
    F.apply (a ++ (l,z • f+g)::b) = z • F.apply (a ++ (l,f)::b) +
      F.apply (a ++ (l,g)::b) := by
  rw [← lift_ket,← lift_ket,← lift_ket,← map_smul,← map_add]
  apply F.relation
  apply LinearMap.ext
  intro x
  simp only [map_add,map_smul,polynomial_ket,product_append,product,Module.End.mul_apply,
    LinearMap.add_apply,LinearMap.smul_apply,W.linear]

end Family
end ChargeLimit.Vacua
