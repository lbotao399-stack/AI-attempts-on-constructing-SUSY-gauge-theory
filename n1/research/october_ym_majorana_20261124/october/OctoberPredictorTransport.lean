-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Predict

/-! Transport the minimum value before splitting the minimizing and sampled branches. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Wilson YM.Lattice

variable {G : Gauge} (P : Patch) {C : KernelChoices}

theorem recovered_predicts {h : P.Branches C G} {T X : P.Connector G}
    (f : Equiv.Perm P.Points) (j : Equiv.Perm G.El)
    (hf : ∀ x, P.weight (f x) = P.weight x) (he : ∀ x, T x = j (X (f x)))
    (hs : ∀ u, P.bondCost T (j u) = P.bondCost X u) (x : P.Points) :
    P.predictorMass C T x = P.predictorMass C X (f x) ∧
    P.predict C T x = j (P.predict C X (f x)) := by
  have least (Y : P.Connector G) (u : G.El) :
      P.bondCost Y (P.best Y) ≤ P.bondCost Y u := (P.bond_min Y).choose_spec u
  have other (u : G.El) : P.bondCost X (P.best X) ≤ P.bondCost T u := by
    obtain ⟨v, rfl⟩ := j.surjective u
    rw [hs]
    exact least X v
  have same : P.bondCost T (P.best T) = P.bondCost X (P.best X) :=
    le_antisymm ((least T _).trans_eq (hs (P.best X))) (other _)
  have branch : P.usesBest C T ↔ P.usesBest C X := by
    unfold Patch.usesBest
    rw [same]
  by_cases chosen : P.usesBest C X
  · have winner : P.best T = j (P.best X) :=
      (h.predictor_unique T (branch.mpr chosen)).unique (least T) (by
        intro u
        rw [hs]
        exact other u)
    simp only [Patch.predictorMass, Patch.predict, if_pos chosen, if_pos (branch.mpr chosen),
      winner, and_self]
  · simp only [Patch.predictorMass, Patch.predict, if_neg chosen, if_neg (mt branch.mp chosen),
      hf, he, and_self]

theorem recovered_bond_gauge {h : P.Branches C G} (u v : G.El) (X : P.Connector G)
    (x : P.Points) :
    P.predictorMass C (fun i => u * X i * v) x = P.predictorMass C X x ∧
    P.predict C (fun i => u * X i * v) x = u * P.predict C X x * v := by
  apply recovered_predicts P (h := h) (Equiv.refl _)
    ((Equiv.mulLeft u).trans (Equiv.mulRight v)) (fun _ => rfl) (fun _ => rfl) _ x
  intro q
  unfold Patch.bondCost
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change G.price (u * X i * v * (u*q*v)⁻¹) = G.price (X i * q⁻¹)
  convert G.price_conj u (X i * q⁻¹) using 2
  group

theorem recovered_bond_pull {h : P.Branches C G} (s : Signed) (X : P.Connector G)
    (x : P.Points) :
    P.predictorMass C (X ∘ P.offset s) x = P.predictorMass C X (P.offset s x) ∧
    P.predict C (X ∘ P.offset s) x = P.predict C X (P.offset s x) := by
  apply recovered_predicts P (h := h) (P.offset s) (Equiv.refl _)
    (P.weight_invariant s) (fun _ => rfl) _ x
  intro q
  unfold Patch.bondCost
  conv_rhs => rw [← Equiv.sum_comp (P.offset s)]
  simp only [P.weight_invariant, Equiv.refl_apply]

theorem recovered_bond_inv {h : P.Branches C G} (s : Signed) (X : P.Connector G)
    (x : P.Points) :
    P.predictorMass C (X⁻¹ ∘ P.offset s) x = P.predictorMass C X (P.offset s x) ∧
    P.predict C (X⁻¹ ∘ P.offset s) x = (P.predict C X (P.offset s x))⁻¹ := by
  apply recovered_predicts P (h := h) (P.offset s) (Equiv.inv _)
    (P.weight_invariant s) (fun _ => rfl) _ x
  intro q
  unfold Patch.bondCost
  conv_rhs => rw [← Equiv.sum_comp (P.offset s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.weight_invariant]
  congr 1
  simp only [Equiv.inv_apply, inv_inv]
  change G.price ((X (P.offset s i))⁻¹ * q) = G.price (X (P.offset s i) * q⁻¹)
  rw [← G.price_inv (X (P.offset s i) * q⁻¹), mul_inv_rev, inv_inv]
  have rot (v : G.El) : G.price (v⁻¹*q) = G.price (q*v⁻¹) := by
    rw [← G.price_conj v (v⁻¹*q)]
    congr 1
    group
  exact rot _

#print axioms recovered_predicts
#print axioms recovered_bond_gauge
#print axioms recovered_bond_pull
#print axioms recovered_bond_inv
end OctoberRecovery
