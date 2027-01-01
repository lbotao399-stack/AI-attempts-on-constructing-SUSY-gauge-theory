import FieldBasis.Independence

/-! # A filtered basis with exact translation formulas -/

noncomputable section
namespace FieldBasis
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open TensorJets

/-! Filtered generation from independent fields by four total derivatives -/

open Module
variable {a e : Column q}


/-- To prove a chain of linear properties it suffices to check each independent level,
monotonicity, and the cost of differentiating. -/
theorem propagate (sp : Splits q) (L : ℕ → Submodule ℂ Label) (inc : Monotone L)
    (inputs : ∀ n, fresh n (q n) ≤ L (n+2))
    (step : ∀ n μ, ∀ V ∈ L n, D μ V ∈ L (n+2)) :
    ∀ n, Label.dim n ≤ L n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V h
    by_cases a : 2 ≤ k
    · obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
      obtain ⟨d,z⟩ := (sp n).part h
      have b := inputs n (show V - q n V ∈ fresh n (q n) from ⟨d,z⟩)
      suffices q n V ∈ L (n+2) from (sub_add_cancel V _ ▸ add_mem b this)
      obtain ⟨W,g,U,u,e⟩ := in_cover.mp ((sp n).onto V)
      rw [← e,divD_apply]
      apply add_mem (inc (Nat.le_succ _) (ih (n+1) (by omega) g))
      exact Submodule.sum_mem _ fun μ _ => step n μ _ (ih n (by omega) (mem_vec.mp u μ))
    rw [low_zero h (by omega)]
    exact zero_mem _

def within (q : ℕ → Module.End ℂ Label) (n : ℕ) : Set Label :=
  { V | ∃ a : Column q, degree a ≤ n ∧ vector q a = V }

def partialSpan (q : ℕ → Module.End ℂ Label) (n : ℕ) : Submodule ℂ Label :=
  Submodule.span ℂ (within q n)

theorem partial_mono (q : ℕ → Module.End ℂ Label) : Monotone (partialSpan q) := by
  intro n m le
  apply Submodule.span_mono
  rintro _ ⟨a,g,rfl⟩
  exact ⟨a,g.trans le,rfl⟩

theorem partial_inputs (q : ℕ → Module.End ℂ Label) (n : ℕ) :
    fresh n (q n) ≤ partialSpan q (n+2) := by
  intro V h
  suffices ∀ v : fresh n (q n), v.val ∈ partialSpan q (n+2) from this ⟨V,h⟩
  intro v
  have p : v ∈ Submodule.span ℂ (Set.range (frame q n)) := by
    rw [Basis.span_eq]; trivial
  induction p using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    exact Submodule.subset_span ⟨(⟨n,j⟩,⟨[],by simp⟩),le_rfl,rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ x y => exact add_mem x y
  | smul c _ _ x => exact Submodule.smul_mem _ c x

theorem partial_step (q : ℕ → Module.End ℂ Label) (n : ℕ) (μ : Fin 4)
    (V : Label) (h : V ∈ partialSpan q n) : D μ V ∈ partialSpan q (n+2) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,g,rfl⟩ := h
    rw [D_vector]
    exact neg_mem (Submodule.subset_span ⟨more μ a,by rw [more_degree];omega,rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

theorem filtered (sp : Splits q) (n : ℕ) : partialSpan q n = Label.dim n := by
  refine le_antisymm ?_ (propagate sp _ (partial_mono q) (partial_inputs q) (partial_step q) n)
  apply Submodule.span_le.2
  rintro _ ⟨a,h,rfl⟩
  exact OneMap.dim_mono h (vector_level a)

/-! Unique finite coordinates and sharp derivative costs -/

open Module
variable {a e : Column q}


theorem spanning (sp : Splits q) : ⊤ ≤ Submodule.span ℂ (Set.range (vector q)) := by
  intro V _
  obtain ⟨n,h⟩ := OneMap.exists_dim V
  rw [← filtered sp] at h
  suffices within q n ⊆ Set.range (vector q) from Submodule.span_mono this h
  rintro _ ⟨a,_,rfl⟩
  exact ⟨a,rfl⟩

def basis (sp : Splits q) : Basis (Column q) ℂ Label :=
  Basis.mk (independent sp) (spanning sp)

theorem basis_apply (sp : Splits q) (a : Column q) : basis sp a = vector q a :=
  Basis.mk_apply _ _ _

theorem coordinates (sp : Splits q) (n : ℕ) (V : Label) :
    V ∈ Label.dim n ↔ ∀ a ∈ ((basis sp).repr V).support, degree a ≤ n := by
  let s : Set (Column q) := {a | degree a ≤ n}
  have u : within q n = basis sp '' s := by
    apply Set.ext
    intro X
    constructor
    · rintro ⟨a,d,rfl⟩
      exact ⟨a,d,basis_apply sp a⟩
    rintro ⟨a,d,rfl⟩
    exact ⟨a,d,(basis_apply sp a).symm⟩
  rw [← filtered sp,partialSpan,u]
  constructor
  · intro h
    have m := (basis sp).repr_support_subset_of_mem_span s (m := V) h
    exact fun a v => @m a v
  intro h
  have t : (↑((basis sp).repr V).support : Set (Column q)) ⊆ s := fun a x => h a x
  exact Submodule.span_mono (Set.image_mono t) ((basis sp).mem_span_repr_support V)

theorem sharp (sp : Splits q) (a : Column q) (n : ℕ) :
    vector q a ∈ Label.dim n ↔ degree a ≤ n := by
  classical
  rw [← basis_apply sp,coordinates sp,Basis.repr_self]
  simp only [Finsupp.support_single_ne_zero a (one_ne_zero : (1:ℂ) ≠ 0),Finset.mem_singleton,forall_eq]

theorem decompose (sp : Splits q) (V : Label) :
    ∑ a ∈ ((basis sp).repr V).support, (basis sp).repr V a • vector q a = V := by
  have h := (basis sp).linearCombination_repr V
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
  simpa only [basis_apply] using h

/-! Effect of differentiation on every coordinate and on exact filtration levels -/

open Module
variable {a e : Column q}


def shift (q : ℕ → Module.End ℂ Label) (μ : Fin 4) : Column q ↪ Column q where
  toFun := more μ
  inj' := by
    intro a e h
    refine Prod.ext ?_ ?_
    · have f := congrArg Prod.fst h
      exact f
    have g := congrArg (fun z : Column q => z.2.val) h
    exact Subtype.ext ((put μ).injective g)

theorem differentiate (sp : Splits q) (μ : Fin 4) (V : Label) :
    (basis sp).repr (D μ V) = -((basis sp).repr V).embDomain (shift q μ) := by
  let b := (basis sp).repr.toLinearMap
  let f := Finsupp.lmapDomain ℂ ℂ (shift q μ)
  have k : b ∘ₗ D μ = -(f ∘ₗ b) := by
    apply (basis sp).ext
    intro a
    simp only [LinearMap.comp_apply,LinearMap.neg_apply,b,LinearEquiv.coe_coe,f,
      Finsupp.lmapDomain_apply,Basis.repr_self,Finsupp.mapDomain_single]
    rw [basis_apply,D_vector,map_neg,← basis_apply sp,Basis.repr_self]
    rfl
  have e := LinearMap.congr_fun k V
  rw [Finsupp.embDomain_eq_mapDomain]
  exact e

theorem support_D (sp : Splits q) (μ : Fin 4) (V : Label) :
    ((basis sp).repr (D μ V)).support = ((basis sp).repr V).support.map (shift q μ) := by
  rw [differentiate sp,Finsupp.support_neg,Finsupp.support_embDomain]

theorem strict_level (μ : Fin 4) (n : ℕ) (V : Label) :
    D μ V ∈ Label.dim (n+2) ↔ V ∈ Label.dim n := by
  obtain ⟨q,sp⟩ := splits_exist
  refine ⟨fun h => ?_, D_level μ n V⟩
  rw [coordinates sp,support_D] at h
  rw [coordinates sp]
  intro a v
  have e := h _ (Finset.mem_map.mpr ⟨a,v,rfl⟩)
  change degree (more μ a) ≤ n+2 at e
  rw [more_degree] at e
  omega

#print axioms FieldBasis.propagate
#print axioms FieldBasis.within
#print axioms FieldBasis.partialSpan
#print axioms FieldBasis.partial_mono
#print axioms FieldBasis.partial_inputs
#print axioms FieldBasis.partial_step
#print axioms FieldBasis.filtered
#print axioms FieldBasis.spanning
#print axioms FieldBasis.basis
#print axioms FieldBasis.basis_apply
#print axioms FieldBasis.coordinates
#print axioms FieldBasis.sharp
#print axioms FieldBasis.decompose
#print axioms FieldBasis.shift
#print axioms FieldBasis.differentiate
#print axioms FieldBasis.support_D
#print axioms FieldBasis.strict_level

end FieldBasis
end
