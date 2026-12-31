import ChargeLimit.TranslationCore
import ChargeLimit.SpinLaw

/-! Poincaré covariance of the actual closed operators. The transformed
operator is the closure of the indicated linear combination on the
original domain. No equality of unclosed sums of unbounded operators
is assumed. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B C : D →ₗ[ℂ] H}

lemma transport_graph (U : H ≃ₗᵢ[ℂ] H)
    (hb : (operator B).IsClosable) (hc : (operator C).IsClosable)
    (he : ∀ b : D, ∃ c : D, U b = c ∧ U (B b) = C c) {x y : H}
    (h : (x,y) ∈ (operator B).closure.graph) : (U x,U y) ∈ (operator C).closure.graph := by
  rw [← hb.graph_closure_eq_closure_graph] at h
  rw [← hc.graph_closure_eq_closure_graph]
  have hs : IsClosed {p : H × H | (U p.1,U p.2) ∈ (operator C).graph.topologicalClosure} :=
    (operator C).graph.isClosed_topologicalClosure.preimage
      ((U.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd))
  refine closure_minimal ?_ hs h
  intro p hp
  obtain ⟨b,rfl⟩ := (operator B).mem_graph_iff'.mp hp
  obtain ⟨c,h₁,h₂⟩ := he b
  change (U b,U (B b)) ∈ (operator C).graph.topologicalClosure
  rw [h₁,h₂]
  exact (operator C).graph.le_topologicalClosure ((operator C).mem_graph c)

def CovariantGraph (U : H ≃ₗᵢ[ℂ] H) (B C : H →ₗ.[ℂ] H) : Prop :=
  ∀ x y, (x,y) ∈ B.graph ↔ (U x,U y) ∈ C.graph

lemma CovariantGraph.domain {U : H ≃ₗᵢ[ℂ] H} {B C : H →ₗ.[ℂ] H}
    (h : CovariantGraph U B C) (x : H) :
    x ∈ B.domain ↔ U x ∈ C.domain := by
  constructor
  · intro hx
    have hg := (h x _).mp (B.mem_graph ⟨x,hx⟩)
    obtain ⟨u,hu⟩ := C.mem_graph_iff'.mp hg
    exact (show (u:H) = U x from congrArg Prod.fst hu) ▸ u.property
  · intro hx
    have hg := C.mem_graph ⟨U x,hx⟩
    let y := C ⟨U x,hx⟩
    have ht := (h x (U.symm y)).mpr (by rw [U.apply_symm_apply]; exact hg)
    obtain ⟨u,hu⟩ := B.mem_graph_iff'.mp ht
    exact (show (u:H) = x from congrArg Prod.fst hu) ▸ u.property

def combination (Q : WeylPair D) (b : Fin 2 → ℂ) : D →ₗ[ℂ] H :=
  ∑ α, b α • Q α

lemma combination_adjoint {Q S : WeylPair D}
    (ha : ∀ α (u v : D), ⟪S α u,(v:H)⟫_ℂ = ⟪(u:H),Q α v⟫_ℂ)
    (b : Fin 2 → ℂ) (u v : D) :
    ⟪combination S (star b) u,(v:H)⟫_ℂ = ⟪(u:H),combination Q b v⟫_ℂ := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,ha]
  simp

namespace Physical
variable {T : QuantumTheory} (W : IsWightman T) (a : Supersymmetry T)

lemma transport_operator {B C : T.domain →ₗ[ℂ] T.H} (p : X) (A : Spin)
    (hb : (operator B).IsClosable) (hc : (operator C).IsClosable)
    (h : ∀ u, T.poincare p A (B u) = C (act (kin W) p A u)) :
    CovariantGraph (T.poincare p A) (operator B).closure (operator C).closure := by
  let U := T.poincare p A
  intro x y
  constructor
  · exact transport_graph U hb hc fun b => ⟨act (kin W) p A b,rfl,h b⟩
  · intro he
    have hv (v : T.domain) : ∃ u : T.domain, U.symm v = u ∧ U.symm (C v) = B u := by
      refine ⟨undo (kin W) p A v,?_ ,?_⟩
      · apply U.injective
        rw [U.apply_symm_apply]
        exact congrArg T.domain.subtype (act_undo (kin W) p A v).symm
      · apply U.injective
        rw [U.apply_symm_apply]
        exact ((h _).trans (congrArg C (act_undo (kin W) p A v))).symm
    simpa only [U.symm_apply_apply] using
      (transport_graph U.symm hc hb hv (x:=U x) (y:=U y) he)

def spinRow (A : Spin) (α : Fin 2) : Fin 2 → ℂ := fun β => (A⁻¹).val α β

lemma transport_Q (p : X) (A : Spin) (α : Fin 2) (u : T.domain) :
    T.poincare p A (a.Q α u) = combination a.Q (spinRow A α) (act (kin W) p A u) := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,spinRow]
  exact a.covariant p A α u _ rfl

lemma transport_S (p : X) (A : Spin) (α : Fin 2) (u : T.domain) :
    T.poincare p A (a.Qstar α u) =
      combination a.Qstar (star (spinRow A α)) (act (kin W) p A u) := by
  apply (domain_dense (base W)).eq_of_inner_left ℂ
  intro x hx
  let v : T.domain := undo (kin W) p A ⟨x,hx⟩
  have h : x = (act (kin W) p A v:T.H) :=
    congrArg T.domain.subtype (act_undo (kin W) p A ⟨x,hx⟩).symm
  rw [h,combination_adjoint a.adjoint,← transport_Q W,act_val,act_val,
    (T.poincare p A).inner_map_map,(T.poincare p A).inner_map_map,a.adjoint]

include W in
theorem closed_covariance (p : X) (A : Spin) (α : Fin 2) :
    CovariantGraph (T.poincare p A) (operator (a.Q α)).closure
      (operator (combination a.Q (spinRow A α))).closure ∧
    CovariantGraph (T.poincare p A) (operator (a.Qstar α)).closure
      (operator (combination a.Qstar (star (spinRow A α)))).closure := by
  obtain ⟨_,_,hb,hc,_⟩ := closable (domain_dense (base W)) (a.adjoint α)
  obtain ⟨_,_,hd,he,_⟩ := closable (domain_dense (base W))
    (combination_adjoint a.adjoint (spinRow A α))
  exact ⟨transport_operator W p A hb hd (transport_Q W a p A α),
    transport_operator W p A hc he (transport_S W a p A α)⟩

end Physical
end ChargeLimit
