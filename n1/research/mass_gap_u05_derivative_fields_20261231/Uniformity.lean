import DerivativeFields.Saturation
import DerivativeFields.Leaves

/-! # Both field laws from saturation -/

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
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : OneMap.Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ OneMap.Fam} {B : ℕ → Submodule ℂ OneMap.Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] OneMap.Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeOpen
open LatticeDag.Split hiding Fam
variable {names : FieldNodes.Names}

/-! One set of derivatives and the field equations for all smooth kernels. -/

def Equations (P : Programme) (O : Selection P.R → Moves) (Y : Ordered.Fields P) : Prop :=
  ∀ G, LatticeOpen.Words P O Y G → FieldNodes.FieldEquations P ⟨opsOf O, G⟩

theorem ordinary_count (l : SmallLattice P O notes aux names Y)
    (ha : ∀ V, fam P.R V ∈ A) (up : ∀ n, Upper P.tr A n (freeSize n)) :
    Equations P O Y :=
  fun _ w => equations ha up (near_of_ordered l.renorm l.contact l.many l.mass) w.smooth w.words

theorem fixed_derivatives (ha : ∀ V, fam P.R V ∈ A)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO Y.R))
    (ht : ∀ s μ, Tied P.R A μ ((O s).der μ)) : Goal P O Y :=
  goal_of_rule fun s μ => tied_insertion ha (ht s μ) hn s

def Uniform (P : Programme) (A : Submodule ℂ OneMap.Fam) (L : Fin 4 → Module.End ℂ Label)
    (hd : ∀ μ, Raises (L μ)) : Prop :=
  (∀ μ, Tied P.R A μ (L μ)) ∧ (∀ μ, Axial μ (L μ)) ∧
    ∀ (Y : Ordered.Fields P) (O : Selection P.R → Moves),
      Ordered.Near P.tr (corrA P.R) (corrAO Y.R) →
      let O' := install O (fun _ => L) (fun _ => hd)
      Rule P O' Y.R ∧ Goal P O' Y ∧ Equations P O' Y

theorem uniform_of_saturation (h : Saturated K A freeSize) (c : Coherent K A P.R) :
    ∃ L hd, Uniform P A L hd := by
  obtain ⟨L,hd,ht,ha,f⟩ := uniform_rule h.levels c
  refine ⟨L, hd, ht, ha, fun Y O hn => ?_⟩
  exact ⟨f Y O hn, goal_of_rule (f Y O hn),
    fun _ w => equations c.covers.admitted h.upper hn w.smooth w.words⟩

/-! One choice of coefficients and operations before any selections or theories. -/

theorem synthesis (h : Saturated J A freeSize) :
    ∃ R : Renormalization tr, ∃ (L : Fin 4 → Module.End ℂ Label) (hd : ∀ μ, Raises (L μ)),
      Coherent J A R ∧ (∀ n, Exhausts R A n) ∧
      (∀ n, Module.finrank ℂ (invisible R A n) =
        Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)) ∧
      ∀ t, Uniform ⟨tr, R, t⟩ A L hd := by
  obtain ⟨R, c⟩ := h.levels.choose
  obtain ⟨L, hd, ht, ha⟩ := h.levels.operators c
  refine ⟨R, L, hd, c, h.full c, free_count h c, fun t => ⟨ht, ha, ?_⟩⟩
  intro Y O hn
  let O' := install O (fun _ => L) (fun _ => hd)
  have u : Rule ⟨tr, R, t⟩ O' Y.R :=
    fun s μ => tied_insertion (P := ⟨tr, R, t⟩) c.covers.admitted (ht μ) hn s
  exact ⟨u, goal_of_rule u, fun _ w =>
    equations (P := ⟨tr, R, t⟩) c.covers.admitted h.upper hn w.smooth w.words⟩

theorem Uniform.at_lattice {L : Fin 4 → Module.End ℂ Label} {hd : ∀ μ, Raises (L μ)}
    (u : Uniform P A L hd) (l : SmallLattice P O notes aux names Y) :
    let O' := install O (fun _ => L) (fun _ => hd)
    SmallLattice P O' notes aux names Y ∧ Goal P O' Y ∧ Equations P O' Y :=
  ⟨same_lattice l _ _, (u.2.2 Y O (near_of_ordered l.renorm l.contact l.many l.mass)).2⟩

#print axioms DerivativeFields.Equations
#print axioms DerivativeFields.ordinary_count
#print axioms DerivativeFields.fixed_derivatives
#print axioms DerivativeFields.Uniform
#print axioms DerivativeFields.uniform_of_saturation
#print axioms DerivativeFields.synthesis
#print axioms DerivativeFields.Uniform.at_lattice

end DerivativeFields
end
