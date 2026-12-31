import ChargeLimit.InvariantVectors

/-! The images of invariant vectors under a compact polynomial are
defined by the domain adjoint. In particular the invariant vectors
need not lie in the given domain. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]
    {A D : Op T}

lemma has_image (ha : LocalPoly A) (hd : Adj A D) (x : Fixed W) :
    ∃ y, Image D x y := by
  obtain ⟨_,_,_,hu,hb,_⟩ := accessible W x A A ha ha
  exact exists_image W hd hu hb

def actionOf (ha : LocalPoly A) (hd : Adj A D) : Fixed W →ₗ[ℂ] T.H where
  toFun x := (has_image W ha hd x).choose
  map_add' x y := by
    apply (has_image W ha hd (x+y)).choose_spec.unique W
    intro p
    rw [inner_add_left,Submodule.coe_add,inner_add_left,
      (has_image W ha hd x).choose_spec p,(has_image W ha hd y).choose_spec p]
  map_smul' z x := by
    apply (has_image W ha hd (z • x)).choose_spec.unique W
    intro p
    rw [RingHom.id_apply,inner_smul_left,Submodule.coe_smul,inner_smul_left,
      (has_image W ha hd x).choose_spec p]

open Classical in
def action (A : Op T) : Fixed W →ₗ[ℂ] T.H :=
  if ha : LocalPoly A then actionOf W ha (ha.adjoint (kinBase W)).choose_spec.2 else 0

lemma image (ha : LocalPoly A) (hd : Adj A D) (x : Fixed W) : Image D x (action W A x) := by
  rw [action,dif_pos ha]
  have hu := (ha.adjoint (kinBase W)).choose_spec.2
  have he : (ha.adjoint (kinBase W)).choose = D := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    apply (domain_dense W).eq_of_inner_left ℂ
    exact fun q hq => (hu p ⟨q,hq⟩).trans (hd p ⟨q,hq⟩).symm
  exact he ▸ (show Image (ha.adjoint (kinBase W)).choose x (actionOf W ha hu x) from
    (has_image W ha hu x).choose_spec)

lemma action_omega (ha : LocalPoly A) :
    action W A (omega W) = (A (vacuum (kinBase W)):T.H) := by
  obtain ⟨_,_,hd⟩ := ha.adjoint (kinBase W)
  exact (image W ha hd (omega W)).unique W (hd.symm (vacuum (kinBase W)))

lemma action_limit (ha : LocalPoly A) {x : Fixed W} {C : ℝ} {u : ℕ → T.domain}
    (ht : Tendsto (fun n => (u n:T.H)) atTop (𝓝 (x:T.H))) (hb : ∀ n, ‖(A (u n):T.H)‖ ≤ C)
    (w : T.H) : Tendsto (fun n => ⟪w,(A (u n):T.H)⟫_ℂ) atTop (𝓝 ⟪w,action W A x⟫_ℂ) := by
  obtain ⟨_,_,hd⟩ := ha.adjoint (kinBase W)
  simpa only [star_inner_eq] using (weak_image W hd ht hb (image W ha hd x) w).star

end ChargeLimit.Vacua
