import FieldBasis.Shells

/-! # A finite test in each filtration degree -/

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

/-! One response from the local finite tests at a fixed weight -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}


def ordinary (A : Renormalization P₀.tr) (d : ℕ) (p : Shell P₀ q) :
    Label.dim d →ₗ[ℂ] Stream where
  toFun W i N := corrAO A (p.sel.p i) (p.sel.c N) ((W.val,p.test)::p.rest)
  map_add' V W := by
    funext i N
    exact slot_add A _ _ [] _ _ _ _
  map_smul' r V := by
    funext i N
    exact slot_mul A _ _ [] _ _ _ _

def centred (A : Renormalization P₀.tr) (C : Fin 4 → Label) (V : Label)
    (U : Selection P₀.R → Test → ℂ) (p : Shell P₀ q) : Stream := fun i N =>
  flux A p.sel C V p.test p.mask p.rest i N -
    U p.sel p.test * corrAO A (p.sel.p i) (p.sel.c N) p.rest

theorem match_linear (a : anchored A C V U) (p : Shell P₀ q) (W : Label.dim d) :
    matched A C V W.val p ↔
    Tiny fun i N => centred A C V U p i N - ordinary A d p W i N := by
  rw [matched_iff a]
  have e (i N : ℕ) :
      residual A p.sel C V W.val p.test p.mask (U p.sel p.test) i N p.rest =
        centred A C V U p i N - ordinary A d p W i N := by
    simp only [residual,centred,ordinary,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  exact ⟨fun h => h.congr e,fun h => h.congr fun i N => (e i N).symm⟩

theorem local_iff :
    localTests q A C V d ↔ ∃ W : Label.dim d, fits q A C V W.val := by
  constructor
  · intro h
    obtain ⟨U,k⟩ := h.anchored
    have e := few_streams (I := Shell P₀ q) (ordinary A d) (centred A C V U)
    simp only [← match_linear k] at e
    obtain ⟨W,t⟩ := e.mpr h
    exact ⟨W,(fits_iff k).mpr t⟩
  rintro ⟨W,t⟩ _ _ u
  exact ⟨W,fun j => t.matched (u j)⟩

/-! Finite criterion for the existence of a translation-compatible Ward variation -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}


def testsFor (q : ℕ → Module.End ℂ Label) (A : Renormalization P₀.tr)
    (C : Fin 4 → Label) : Prop :=
  ∀ n j, localTests q A C (origin q n j) (n+3)

def acts (A : Renormalization P₀.tr) (C : Fin 4 → Label) (δ : Module.End ℂ Label) : Prop :=
  overhead 1 δ ∧ FluxIsVariation P₀ A C δ

theorem acts.tests (v : acts A C δ) (q : ℕ → Module.End ℂ Label) : testsFor q A C := by
  intro n j
  apply local_iff.mpr
  exact ⟨⟨_,v.1 _ _ (frame q n j).property.1⟩,restricted v.2 q _⟩

theorem testsFor.build (p : testsFor q A C) (sp : Splits q) (a : Compatible A) :
    ∃ δ, acts A C δ ∧ Intertwines δ := by
  choose W e using fun n j => local_iff.mp (p n j)
  let T : Assign q := fun n j => (W n j).val
  have b : bounded 1 T := fun n j => (W n j).property
  have d := prolongation_comm sp T
  refine ⟨prolongation sp T,⟨prolongation_level sp b,ward_of_core sp a d ?_⟩,d⟩
  intro n j
  rw [prolongation_agrees sp T]
  exact e n j

theorem ward_test (sp : Splits q) (a : Compatible A) :
    (∃ δ, acts A C δ) ↔ testsFor q A C :=
  ⟨fun ⟨_,v⟩ => v.tests q,fun h => (h.build sp a).imp fun _ e => e.1⟩

theorem commuting_test (sp : Splits q) (a : Compatible A) :
    (∃ δ, acts A C δ ∧ Intertwines δ) ↔ testsFor q A C :=
  ⟨fun ⟨_,v,_⟩ => v.tests q,fun h => h.build sp a⟩

theorem sharpen (sp : Splits q) (a : Compatible A) (p : acts A C δ) :
    ∃ Δ, acts A C Δ ∧ Intertwines Δ ∧ ∀ n j, Δ (origin q n j) = δ (origin q n j) := by
  let T : Assign q := fun n j => δ (origin q n j)
  have b : bounded 1 T := fun n j => p.1 _ _ (frame q n j).property.1
  have d := prolongation_comm sp T
  have g := prolongation_agrees sp T
  refine ⟨_,⟨prolongation_level sp b,ward_of_core sp a d ?_⟩,d,g⟩
  intro n j
  rw [g]
  exact restricted p.2 q _

/-! Installing the two variations while retaining all six named fields -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}


/-- Keep every label of the original list. Its two variation fields are replaced together. -/
def installPair (n : FieldNodes.Names) (T : Fin 2 → Module.End ℂ Label) : FieldNodes.Names :=
  { n with δ := T, δb := (mirrored { n with δ := T }).δb }

theorem bar_apply (n : FieldNodes.Names) (T : Fin 2 → Module.End ℂ Label)
    (α : Fin 2) (V : Label) :
    (installPair n T).δb α V = ρ (T α (ρ (lpar V))) := rfl

theorem bar_comm (n : FieldNodes.Names) (α : Fin 2) (e : Intertwines (T α)) :
    Intertwines ((installPair n T).δb α) := by
  intro μ V
  have f (W : Label) : D μ (ρ W) = eps μ (0-1) • ρ (D μ W) := (D_axial μ).1 _ W
  rw [bar_apply,bar_apply,f,← e,f,(D_axial μ).2,map_smul,LinearMap.map_smulₛₗ,eps_real,
    smul_smul,eps_sq,one_smul]

theorem pair_conditions (h : ListConditions names) (b : ∀ α, overhead 1 (T α)) :
    ListConditions (installPair names T) := by
  have r {k} {V : Label} (v : V ∈ Label.dim k) : ρ V ∈ Label.dim k := lrefl_dim _ v
  have u := h.mirror
  refine ⟨h.name,h.odd,⟨h.dims.φ,h.dims.φb,h.dims.R,fun α k V v =>
    ⟨b α k V v,r (b α k _ (r (lpar_dim v)))⟩⟩,?_⟩
  exact ⟨⟨u.φ,u.R,u.J,u.Θ⟩,fun _ _ => rfl⟩

def testsHalf (q : ℕ → Module.End ℂ Label) (A : Renormalization P₀.tr)
    (names : FieldNodes.Names) : Prop :=
  ∀ α, testsFor q A (fun μ => names.J μ α)

def supplies (A : Renormalization P₀.tr) (names : FieldNodes.Names)
    (T : Fin 2 → Module.End ℂ Label) : Prop :=
  ListConditions (installPair names T) ∧ WardBesideHalf P₀ A (installPair names T) ∧
  ∀ α, Intertwines (T α) ∧ Intertwines ((installPair names T).δb α)

theorem half_iff (sp : Splits q) (a : Compatible A) (g : ListConditions names) :
    (∃ T, supplies A names T) ↔ testsHalf q A names := by
  constructor
  · rintro ⟨T,h,w,_⟩ α
    have k : acts A (fun μ => names.J μ α) (T α) :=
      ⟨fun n V v => (h.dims.δ α n V v).1,w α⟩
    exact k.tests q
  intro y
  choose T t d using fun α => (y α).build sp a
  exact ⟨T,pair_conditions g (fun α => (t α).1),fun α => (t α).2,
    fun α => ⟨d α,bar_comm _ α (d α)⟩⟩

theorem refine_pair (sp : Splits q) (a : Compatible A) (g : ListConditions names)
    (w : WardBesideHalf P₀ A names) :
    ∃ T, supplies A names T ∧ ∀ α n j, T α (origin q n j) = names.δ α (origin q n j) := by
  have x (α : Fin 2) : acts A (fun μ => names.J μ α) (names.δ α) :=
    ⟨fun n V v => (g.dims.δ α n V v).1,w α⟩
  choose T t d f using fun α => sharpen sp a (x α)
  exact ⟨T,⟨pair_conditions g (fun α => (t α).1),fun α => (t α).2,
    fun α => ⟨d α,bar_comm _ α (d α)⟩⟩,f⟩

#print axioms FieldBasis.ordinary
#print axioms FieldBasis.centred
#print axioms FieldBasis.match_linear
#print axioms FieldBasis.local_iff
#print axioms FieldBasis.testsFor
#print axioms FieldBasis.acts
#print axioms FieldBasis.acts.tests
#print axioms FieldBasis.testsFor.build
#print axioms FieldBasis.ward_test
#print axioms FieldBasis.commuting_test
#print axioms FieldBasis.sharpen
#print axioms FieldBasis.installPair
#print axioms FieldBasis.bar_apply
#print axioms FieldBasis.bar_comm
#print axioms FieldBasis.pair_conditions
#print axioms FieldBasis.testsHalf
#print axioms FieldBasis.supplies
#print axioms FieldBasis.half_iff
#print axioms FieldBasis.refine_pair

end FieldBasis
end
