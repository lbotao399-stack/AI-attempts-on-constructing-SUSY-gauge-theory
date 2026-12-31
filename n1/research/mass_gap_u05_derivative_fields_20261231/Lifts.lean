import DerivativeFields.Linear

/-! # A filtered lift on all labels -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
variable {L B : Label →ₗ[ℂ] Y}

/-! Linear selection at a prescribed dimension. -/

/-- The choices for individual input labels need not respect any relations. -/
theorem stage_map (n : ℕ)
    (h : ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim (n + 2), L W = B V) :
    ∃ S : Module.End ℂ Label, (∀ V, S V ∈ Label.dim (n + 2)) ∧
      ∀ V ∈ Label.dim n, L (S V) = B V := by
  obtain ⟨p, ⟨hp, ep⟩, -⟩ := exists_proj n
  let f := L.comp (Label.dim (n + 2)).subtype
  have mem : ∀ V, (B.comp p) V ∈ LinearMap.range f := by
    intro V
    obtain ⟨W, hW, e⟩ := h _ (hp V)
    exact ⟨⟨W, hW⟩, e⟩
  let g := (B.comp p).codRestrict (LinearMap.range f) mem
  obtain ⟨u, hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨(Label.dim (n+2)).subtype.comp (u.comp g), fun V => (u (g V)).property, ?_⟩
  intro V hV
  have key : f.rangeRestrict (u (g V)) = g V := LinearMap.ext_iff.mp hu (g V)
  change f (u (g V)) = B V
  exact (congrArg Subtype.val key).trans (congrArg B (ep V hV))

/-! Extend the choices coherently along the increasing filtration. -/

/-- Keep the preceding levels and use the next choice only on the added directions. -/
def build (S p : ℕ → Module.End ℂ Label) : ℕ → Module.End ℂ Label
  | 0 => S 0
  | n + 1 => build S p n ∘ₗ p n + S (n + 1) ∘ₗ (LinearMap.id - p n)

theorem build_step (S p : ℕ → Module.End ℂ Label) (n : ℕ) (V : Label) :
    build S p (n + 1) V = build S p n (p n V) + S (n + 1) (V - p n V) := rfl

theorem stages (h : ∀ n, ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim (n + 2), L W = B V) :
    ∃ Q : ℕ → Module.End ℂ Label,
      (∀ n, ∀ V ∈ Label.dim n, Q (n+1) V = Q n V) ∧
      ∀ n, ∀ V ∈ Label.dim n, Q n V ∈ Label.dim (n+2) ∧ L (Q n V) = B V := by
  choose S hS eS using fun n => stage_map n (h n)
  choose p hp _ using exists_proj
  refine ⟨build S p, ?_, ?_⟩
  · intro n V hV
    rw [build_step, (hp n).2 V hV, sub_self, map_zero, add_zero]
  intro n
  induction n with
  | zero => exact fun V hV => ⟨hS 0 V, eS 0 V hV⟩
  | succ n ih =>
    intro V hV
    obtain ⟨hm, he⟩ := ih _ ((hp n).1 V)
    rw [build_step]
    refine ⟨add_mem (dim_mono (Nat.le_succ _) hm) (hS _ _), ?_⟩
    have h' := sub_mem hV (dim_mono (Nat.le_succ _) ((hp n).1 V))
    rw [map_add, he, eS _ _ h', map_sub, add_sub_cancel]

/-! One operator on the full label space. -/

/-- The increase of two in the integer grading is exactly one engineering dimension. -/
def Raises (D : Module.End ℂ Label) : Prop :=
  ∀ n, ∀ V ∈ Label.dim n, D V ∈ Label.dim (n + 2)

/-- A filtered linear lift with no injectivity or closedness hypothesis on the reading map.
The assembly along the exhaustion follows the extension argument of `OneMap.exists_glue`. -/
theorem filtered_lift (h : ∀ n, ∀ V ∈ Label.dim n,
    ∃ W ∈ Label.dim (n + 2), L W = B V) :
    ∃ D : Module.End ℂ Label, Raises D ∧ ∀ V, L (D V) = B V := by
  obtain ⟨Q, step, spec⟩ := stages h
  have stable : ∀ k j, k ≤ j → ∀ V ∈ Label.dim k, Q j V = Q k V := by
    intro k j hkj V hV
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [step j V (dim_mono hj hV), ih]
  choose d hd using exists_dim
  let act := fun V => Q (d V) V
  have key : ∀ n, ∀ V ∈ Label.dim n, act V = Q n V := by
    intro n V hV
    exact (stable _ _ (le_max_left (d V) n) _ (hd V)).symm.trans
      (stable _ _ (le_max_right (d V) n) V hV)
  refine ⟨{ toFun := act, map_add' := ?_, map_smul' := ?_ }, ?_, fun V => (spec _ _ (hd V)).2⟩
  · intro V W
    have hV := dim_mono (le_max_left (d V) (d W)) (hd V)
    have hW := dim_mono (le_max_right (d V) (d W)) (hd W)
    rw [key _ _ (add_mem hV hW), key _ _ hV, key _ _ hW, map_add]
  · intro c V
    rw [key _ _ (Submodule.smul_mem _ c (hd V)), map_smul]
    rfl
  · intro n V hV
    change act V ∈ _
    rw [key n V hV]
    exact (spec n V hV).1

#print axioms DerivativeFields.stage_map
#print axioms DerivativeFields.build
#print axioms DerivativeFields.build_step
#print axioms DerivativeFields.stages
#print axioms DerivativeFields.Raises
#print axioms DerivativeFields.filtered_lift

end DerivativeFields
end
