import FieldBasis.Theories

/-! # Reconstruction and preservation of the open leaves -/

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

/-! Stability of the previously separated lattice and continuum obligations -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}

variable {τ : Module.End ℂ Label} {E : Euclid P₀}
open LatticeDag.Split LatticeDag.BoundsSplit
variable {O : Selection P₀.R → Moves} {H : Selection P₀.R → Points}
variable {Y : Ordered.Fields P₀} {notes : BoundsSplit.Notes P₀.tr}
variable {aux : LatticeGap.Xi.Auxiliary P₀} {t : Selection P₀.R → Mixture}


theorem change_common (r : Realized P₀ O Y) (m : MirrorList names)
    (e : WardBesideHalf P₀ Y.R (installPair names T))
    (h : LatticeOpen.CommonLeaves P₀ O notes aux names Y) :
    LatticeOpen.CommonLeaves P₀ O notes aux (installPair names T) Y := by
  have k {G t} := (r.theories_iff (H := G) (t := t) m h.wardBeside e).mpr
  refine ⟨h.filledCells,h.manyFields,h.reflectionPositive,h.derivatives,h.wordRotation,
    h.latticeRotations,h.fluxFormula,fun G t b => h.sectorFreeLimit G t (k b),
    fun G t b => h.shortDistanceFrame G t (k b),fun G t b => h.runningWitness G t (k b),
    fun G t b => h.expansionBound G t (k b),e,fun G t b => h.stressWard G t (k b),
    fun G t b => h.rSquareHalf G t (k b),fun G t b => h.halfMultiplet G t (k b),
    ?_,h.twistedPair,h.periodicEstimate,fun G t b => h.nullOnP G t (k b),
    fun G t b => h.sameExpansion G t (k b)⟩
  intro G t b
  obtain ⟨c,u⟩ := h.latticeCharge G t (k b)
  exact ⟨c,u.order,u.dim,u.rot,u.φ,u.Jb,u.words⟩

theorem improve_common (sp : Splits q) (a : Compatible Y.R) (r : Realized P₀ O Y)
    (g : ListConditions names) (h : LatticeOpen.CommonLeaves P₀ O notes aux names Y) :
    ∃ T, supplies Y.R names T ∧ (∀ α n j, T α (origin q n j) = names.δ α (origin q n j)) ∧
      LatticeOpen.CommonLeaves P₀ O notes aux (installPair names T) Y ∧
      (∀ G t, LatticeOpen.Theories P₀ O names Y G t ↔
        LatticeOpen.Theories P₀ O (installPair names T) Y G t) := by
  obtain ⟨T,u,b⟩ := refine_pair sp a g h.wardBeside
  exact ⟨T,u,b,change_common r g.mirror u.2.1 h,fun _ _ =>
    r.theories_iff g.mirror h.wardBeside u.2.1⟩

theorem improve_open (sp : Splits q) (a : Compatible Y.R) (r : Realized P₀ O Y)
    (g : ListConditions names) (h : LatticeOpen.OpenLeaves P₀ O notes aux names Y) :
    ∃ T, supplies Y.R names T ∧ (∀ α n j, T α (origin q n j) = names.δ α (origin q n j)) ∧
      LatticeOpen.OpenLeaves P₀ O notes aux (installPair names T) Y := by
  obtain ⟨T,u,b,p,_⟩ := improve_common sp a r g h.toCommonLeaves
  exact ⟨T,u,b,p,h.massComparison,h.contact⟩

theorem improve_massless (sp : Splits q) (a : Compatible Y.R) (r : Realized P₀ O Y)
    (g : ListConditions names) (h : LatticeOpen.MasslessLeaves P₀ O notes aux names Y) :
    ∃ T, supplies Y.R names T ∧ (∀ α n j, T α (origin q n j) = names.δ α (origin q n j)) ∧
      LatticeOpen.MasslessLeaves P₀ O notes aux (installPair names T) Y := by
  obtain ⟨T,u,b,p,_⟩ := improve_common sp a r g h.toCommonLeaves
  exact ⟨T,u,b,p,h.contactZero⟩

/-! One simultaneous choice from the remaining tests on the integrated laws -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}

variable {τ : Module.End ℂ Label} {E : Euclid P₀}
open LatticeDag.Split LatticeDag.BoundsSplit
variable {O : Selection P₀.R → Moves} {H : Selection P₀.R → Points}
variable {Y : Ordered.Fields P₀} {notes : BoundsSplit.Notes P₀.tr}
variable {aux : LatticeGap.Xi.Auxiliary P₀} {t : Selection P₀.R → Mixture}


/-- The translation assigned in TotalJets, in every selection. -/
abbrev useD {P : Programme} (O : Selection P.R → Moves) : Selection P.R → Moves :=
  install O (fun _ => D) (fun _ => D_level)

theorem change_remaining (r : Remaining P₀ O names Y) :
    Remaining P₀ O (installPair names T) Y :=
  fun G w => ⟨(r G w).labels,(r G w).chess⟩

theorem producers (a : Compatible Y.R) (l : SmallLattice P₀ O notes aux names Y)
    (ch : Energy.Choice P₀.tr) (g : Grid notes) (r : Remaining P₀ O names Y) :
    ∃ H, LatticeOpen.Words P₀ (useD O) Y H ∧
      SmallPoints P₀ ⟨opsOf (useD O),H⟩ names ∧ LatticeFacts P₀ ⟨opsOf (useD O),H⟩ := by
  have k := same_lattice l (fun _ => D) (fun _ => D_level)
  obtain ⟨H,w,s,h⟩ := LatticeDag.functions ch g k
  have v : LatticeOpen.Words P₀ (useD O) Y H := ⟨w,s⟩
  have u := same_words O v
  have p := unchanged u (r H u) (Compatible.goal O a)
  exact ⟨H,v,p,h p⟩

theorem simultaneous_lattice (sp : Splits q) (a : Compatible Y.R)
    (b : Background P₀ O notes aux names Y) (w : testsHalf q Y.R names)
    (ch : Energy.Choice P₀.tr) (g : Grid notes) (c : FieldNodes.ClosedLeaves)
    (r : Remaining P₀ O names Y) :
    ∃ T, SmallLattice P₀ (useD O) notes aux (installPair names T) Y ∧
      (∀ α, Intertwines (T α) ∧ Intertwines ((installPair names T).δb α)) ∧
      Goal P₀ (useD O) Y ∧ Realized P₀ (useD O) Y ∧
      (ExactNull P₀ (useD O) Y ↔ Counts P₀ Y) ∧
      ∃ G t, LatticeOpen.Theories P₀ (useD O) (installPair names T) Y G t ∧
        LatticeFacts P₀ ⟨opsOf (useD O),G⟩ ∧
        (Counts P₀ Y → Nodes (withLimit P₀ t)) := by
  obtain ⟨T,l,d⟩ := b.build sp a w
  have l' := same_lattice l (fun _ => D) (fun _ => D_level)
  obtain ⟨G,v,p,f⟩ := producers a l ch g (change_remaining r)
  obtain ⟨t,k,n,u⟩ := LatticeDag.limits ch c g l' v.words p f
  have h : LatticeOpen.Theories P₀ (useD O) (installPair names T) Y G t :=
    ⟨v,k,n,u⟩
  exact ⟨T,l',d,Compatible.goal O a,⟨c,G,v,f⟩,exact_iff v,G,t,h,f,
    fun e => lift_nodes f c (exact_of_counts _ e) h⟩

#print axioms FieldBasis.change_common
#print axioms FieldBasis.improve_common
#print axioms FieldBasis.improve_open
#print axioms FieldBasis.improve_massless
#print axioms FieldBasis.useD
#print axioms FieldBasis.change_remaining
#print axioms FieldBasis.producers
#print axioms FieldBasis.simultaneous_lattice

end FieldBasis
end
