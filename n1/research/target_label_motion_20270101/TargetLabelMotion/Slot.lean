import TargetLabelMotion.Smearing

/-! A test with a hole at any position. Spectators on both sides are retained in order. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}

structure Slot (R : Type) [Zero R] where
  left : Word R
  f : Test
  right : Word R
  ok : Disjoined (left ++ (0,f) :: right)

def Slot.fill {R : Type} [Zero R] (q : Slot R) (r : R) := q.left ++ (r,q.f) :: q.right

theorem Slot.disjoint {R : Type} [Zero R] (q : Slot R) (r : R) : Disjoined (q.fill r) := by
  have h := q.ok
  simp only [Slot.fill,Disjoined,List.forall_mem_append,List.forall_mem_cons,
    List.pairwise_append,List.pairwise_cons] at h ⊢
  exact h

theorem Slot.factored {R V : Type} [Zero R] (q : Slot R) {π : R → V}
    {r s : R} (e : π r = π s) :
    (q.fill r).map (fun u => (π u.1, u.2)) = (q.fill s).map (fun u => (π u.1, u.2)) := by
  simp [Slot.fill,e]

theorem cutoff_row (hc : IsCutoff c) (m n : ℕ) (q : Slot X.R) :
    ∃ L : X.R →ₗ[ℂ] ℂ, ∀ r, X.value c β m n (q.fill r) = L r := by
  obtain ⟨E,he,-⟩ := linearExpectation (N m n) (β m n) c hc
  let F := observable X m n q.f
  let a := product X m n q.left
  let b := product X m n q.right
  let T : X.R →ₗ[ℂ] Observables (N m n) :=
    { toFun := fun r => a * (F r * b)
      map_add' := fun r s => by simp only [map_add,add_mul,mul_add]
      map_smul' := fun z r => by simp only [map_smul,smul_mul_assoc,mul_smul_comm,RingHom.id_apply] }
  refine ⟨E.comp T, fun r => ?_⟩
  rw [product_eq X m n E he]
  simp only [product, Slot.fill, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  rfl

end
end TargetLabelMotion

#print axioms TargetLabelMotion.Slot.fill
#print axioms TargetLabelMotion.Slot.disjoint
#print axioms TargetLabelMotion.Slot.factored
#print axioms TargetLabelMotion.cutoff_row
