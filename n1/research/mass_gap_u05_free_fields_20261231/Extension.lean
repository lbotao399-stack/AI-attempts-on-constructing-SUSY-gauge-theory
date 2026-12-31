import FieldBasis.Basis

/-! # Translation-equivariant extension and induction -/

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

/-! Universal property of translations on the smooth quotient -/

open Module
variable {a e : Column q}
variable {r : ℕ} {L : Module.End ℂ Label}


abbrev Assign (q : ℕ → Module.End ℂ Label) := ∀ n, Node q n → Label

def bounded (r : ℕ) (u : Assign q) : Prop :=
  ∀ n j, u n j ∈ Label.dim (n+2+r)

def overhead (r : ℕ) (L : Module.End ℂ Label) : Prop :=
  ∀ n, ∀ V ∈ Label.dim n, L V ∈ Label.dim (n+r)

def agreesOn (L : Module.End ℂ Label) (u : Assign q) : Prop :=
  ∀ n j, L (origin q n j) = u n j

variable {u : Assign q}

def prolongation (sp : Splits q) (u : Assign q) : Module.End ℂ Label :=
  (basis sp).constr ℂ fun a => reverseD a.2.val (u a.1.1 a.1.2)

theorem prolongation_vec (sp : Splits q) (u : Assign q) (a : Column q) :
    prolongation sp u (vector q a) = reverseD a.2.val (u a.1.1 a.1.2) := by
  rw [← basis_apply sp,prolongation,Basis.constr_basis]

theorem prolongation_agrees (sp : Splits q) (u : Assign q) :
    agreesOn (prolongation sp u) u := by
  intro n j
  exact prolongation_vec sp u (⟨n,j⟩,⟨[],by simp⟩)

theorem prolongation_comm (sp : Splits q) (u : Assign q) :
    Intertwines (prolongation sp u) := by
  intro μ V
  have e : prolongation sp u ∘ₗ D μ = D μ ∘ₗ prolongation sp u := by
    apply (basis sp).ext
    intro a
    simp only [basis_apply,LinearMap.comp_apply,D_vector,map_neg,prolongation_vec,more,
      reverseD_put,neg_neg]
  exact LinearMap.congr_fun e V

theorem map_derivatives (h : Intertwines L) (γ : List (Fin 4)) (V : Label) :
    L (reverseD γ V) = reverseD γ (L V) := by
  induction γ with
  | nil => rfl
  | cons a l ih => rw [minus_D,map_neg,h,ih,minus_D]

theorem prolongation_unique (sp : Splits q) (h : Intertwines L) (g : agreesOn L u) :
    L = prolongation sp u := by
  apply (basis sp).ext
  intro a
  rw [basis_apply,prolongation_vec,vector,map_derivatives h,g]

theorem prolongation_level (sp : Splits q) (h : bounded r u) :
    overhead r (prolongation sp u) := by
  intro n V v
  rw [← filtered sp] at v
  induction v using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨a,d,rfl⟩ := h'
    rw [prolongation_vec]
    unfold degree at d
    exact OneMap.dim_mono (by omega) (reverse_level _ (h _ _))
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

theorem universal (sp : Splits q) (r : ℕ) (u : Assign q) :
    (∃! L, Intertwines L ∧ overhead r L ∧ agreesOn L u) ↔ bounded r u := by
  constructor
  · rintro ⟨L,⟨_,p,e⟩,_⟩ n j
    rw [← e]
    exact p _ _ (frame q n j).property.1
  intro h
  exact ⟨_,⟨prolongation_comm sp u,prolongation_level sp h,prolongation_agrees sp u⟩,
    fun _ w => prolongation_unique sp w.1 w.2.2⟩

/-! Testing all labels by a linear condition closed under differentiation -/

open Module
variable {a e : Column q}


def elementary (q : ℕ → Module.End ℂ Label) (V : Label) : Prop :=
  ∃ n j, V = origin q n j

theorem elementary_induction (sp : Splits q) {Q : Label → Prop}
    (base : ∀ V, elementary q V → Q V)
    (zero : Q 0) (add : ∀ V W, Q V → Q W → Q (V+W))
    (mul : ∀ c : ℂ, ∀ V, Q V → Q (c • V))
    (step : ∀ μ V, Q V → Q (D μ V)) (V : Label) : Q V := by
  have rev (γ : List (Fin 4)) (V : Label) (h : elementary q V) : Q (reverseD γ V) := by
    induction γ with
    | nil => exact base _ h
    | cons a l ih =>
      rw [minus_D,← neg_one_smul ℂ]
      exact mul _ _ (step _ _ ih)
  have v : V ∈ Submodule.span ℂ (Set.range (vector q)) := spanning sp Submodule.mem_top
  induction v using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    exact rev a.2.val _ ⟨_,_,rfl⟩
  | zero => exact zero
  | add _ _ _ _ x y => exact add _ _ x y
  | smul c _ _ h => exact mul _ _ h

#print axioms FieldBasis.Assign
#print axioms FieldBasis.bounded
#print axioms FieldBasis.overhead
#print axioms FieldBasis.agreesOn
#print axioms FieldBasis.prolongation
#print axioms FieldBasis.prolongation_vec
#print axioms FieldBasis.prolongation_agrees
#print axioms FieldBasis.prolongation_comm
#print axioms FieldBasis.map_derivatives
#print axioms FieldBasis.prolongation_unique
#print axioms FieldBasis.prolongation_level
#print axioms FieldBasis.universal
#print axioms FieldBasis.elementary
#print axioms FieldBasis.elementary_induction

end FieldBasis
end
