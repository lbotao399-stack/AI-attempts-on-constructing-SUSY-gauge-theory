import FieldBasis.Readings

/-! # Invariance of the named theories and the full lattice criterion -/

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

/-! Uniformity of the named theories under commuting replacement -/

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

open MeasureTheory
variable {H₀ : Selection P₀.R → Points}


/-- Just one realization with lattice facts suffices. -/
structure Realized (P₀ : Programme) (O : Selection P₀.R → Moves)
    (Y : Ordered.Fields P₀) : Prop where
  reconstruction : FieldNodes.ClosedLeaves
  exists_facts : ∃ H, LatticeOpen.Words P₀ O Y H ∧ LatticeFacts P₀ ⟨opsOf O,H⟩

theorem Realized.ext (r : Realized P₀ O Y)
    (a : LatticeOpen.Words P₀ O Y H)
    (c : Chosen (withLimit P₀ t) ⟨opsOf O,H⟩)
    (d : FluxIsVariation P₀ Y.R C δ) (e : FluxIsVariation P₀ Y.R C τ)
    (s : Selection P₀.R) (V : Label) :
    (t s).read (δ V) = (t s).read (τ V) ∧
    (t s).read (ρ (δ V)) = (t s).read (ρ (τ V)) := by
  obtain ⟨G,w,f⟩ := r.exists_facts
  have l : LatticeFacts (withLimit P₀ t) ⟨opsOf O,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have B := built l r.reconstruction (transfer_chosen w a c) s
  have k := clauses (f.points s) (f.trans s) (f.rot s) (f.der s) B
  have u : (t s).read (δ V) = (t s).read (τ V) :=
    same_read (P₀ := withLimit P₀ t) (E := ⟨opsOf O,G⟩) (s := s)
      (A := Y.R) w.words d e B k V
  have star (W : Label) : (t s).T.star ((t s).read W) = (t s).read (ρ W) := B.star W
  exact ⟨u,by rw [← star,← star,u]⟩

theorem Realized.named_iff (r : Realized P₀ O Y)
    (a : LatticeOpen.Words P₀ O Y H)
    (c : Chosen (withLimit P₀ t) ⟨opsOf O,H⟩)
    (m : MirrorList names)
    (d : WardBesideHalf P₀ Y.R names)
    (e : WardBesideHalf P₀ Y.R (installPair names T)) :
    Named (withLimit P₀ t) names ↔ Named (withLimit P₀ t) (installPair names T) := by
  have v (α : Fin 2) (s : Selection P₀.R) (V : Label) :
      (t s).read (names.δ α V) = (t s).read ((installPair names T).δ α V) :=
    (r.ext a c (d α) (e α) s V).1
  have u (α : Fin 2) (s : Selection P₀.R) (V : Label) :
      (t s).read (names.δb α V) = (t s).read ((installPair names T).δb α V) := by
    rw [m.δb,bar_apply]
    exact (r.ext a c (d α) (e α) s (ρ (lpar V))).2
  constructor
  · intro h s
    have b := h s
    exact ⟨b.φ,b.φb,b.R,b.J,b.Jb,b.Θ,fun α V => (v α s V).symm.trans (b.δ α V),
      fun α V => (u α s V).symm.trans (b.δb α V)⟩
  intro h s
  have b := h s
  exact ⟨b.φ,b.φb,b.R,b.J,b.Jb,b.Θ,fun α V => (v α s V).trans (b.δ α V),
    fun α V => (u α s V).trans (b.δb α V)⟩

theorem Realized.theories_iff (r : Realized P₀ O Y)
    (m : MirrorList names) (d : WardBesideHalf P₀ Y.R names)
    (e : WardBesideHalf P₀ Y.R (installPair names T)) :
    LatticeOpen.Theories P₀ O names Y H t ↔
      LatticeOpen.Theories P₀ O (installPair names T) Y H t :=
  ⟨fun h => ⟨h.toWords,h.chosen,(r.named_iff h.toWords h.chosen m d e).mp h.named,h.supplied⟩,
   fun h => ⟨h.toWords,h.chosen,(r.named_iff h.toWords h.chosen m d e).mpr h.named,h.supplied⟩⟩

/-! All the other lattice inputs and the exact criterion before reconstruction -/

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


/-- The premises of SmallLattice that are independent of the variations.
The zero pair tests only the dimensions and symmetries of the six field names. -/
structure Background (P₀ : Programme) (O : Selection P₀.R → Moves)
    (notes : BoundsSplit.Notes P₀.tr) (aux : LatticeGap.Xi.Auxiliary P₀)
    (names : FieldNodes.Names) (Y : Ordered.Fields P₀) : Prop where
  renorm : OneMap.Renorm aux notes
  labels : ListConditions (installPair names 0)
  translation : GridTranslation notes.raw
  contact : Ordered.Contact notes Y
  filled : Ordered.FilledCellsO (Y.notes notes)
  reflection : Ordered.ReflectionPositiveO (Y.notes notes)
  many : Ordered.ManyFieldsO (Y.notes notes)
  mass : Ordered.MassComparisonO Y.R Y.z (Y.notes notes)
  seam : SeamTranslation notes.raw
  mesh : LatticeTranslation P₀.R
  rotation : Energy.Choice P₀.tr → Energy.BoxFlux P₀ names → WordRotationO P₀ Y.R (opsOf O)
  kernel : Energy.Choice P₀.tr → Energy.BoxFlux P₀ names → OrderedKernel P₀
  flux : Energy.FluxFormulaHalf notes names
  pair : LatticeDag.Xi.TwistedPair aux
  periodic : PeriodicEstimate aux
  shift : TorusTranslation aux

theorem background (h : SmallLattice P₀ O notes aux names Y) :
    Background P₀ O notes aux names Y :=
  ⟨h.renorm,pair_conditions h.list (fun _ _ _ _ => by
    simp),h.translation,h.contact,h.filled,h.reflection,h.many,h.mass,h.seam,
    h.mesh,h.rotation,h.kernel,h.flux,h.pair,h.periodic,h.shift⟩

theorem Background.build (p : Background P₀ O notes aux names Y) (sp : Splits q)
    (a : Compatible Y.R) (u : testsHalf q Y.R names) :
    ∃ T, SmallLattice P₀ O notes aux (installPair names T) Y ∧
      ∀ α, Intertwines (T α) ∧ Intertwines ((installPair names T).δb α) := by
  obtain ⟨T,l,w,b⟩ := (half_iff sp a p.labels).mpr u
  exact ⟨T,⟨p.renorm,l,p.translation,p.contact,p.filled,p.reflection,p.many,p.mass,
    p.seam,p.mesh,p.rotation,p.kernel,p.flux,w,p.pair,p.periodic,p.shift⟩,b⟩

theorem lattice_iff (sp : Splits q) (a : Compatible Y.R) :
    (∃ T, SmallLattice P₀ O notes aux (installPair names T) Y) ↔
      Background P₀ O notes aux names Y ∧ testsHalf q Y.R names := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨?_,fun α => ?_⟩
    · have p := background h
      exact ⟨p.renorm,p.labels,p.translation,p.contact,p.filled,p.reflection,p.many,p.mass,
        p.seam,p.mesh,p.rotation,p.kernel,p.flux,p.pair,p.periodic,p.shift⟩
    have x : acts Y.R (fun μ => names.J μ α) (T α) :=
      ⟨fun k V v => (h.list.dims.δ α k V v).1,h.ward α⟩
    exact x.tests q
  rintro ⟨p,u⟩
  obtain ⟨T,l,_⟩ := p.build sp a u
  exact ⟨T,l⟩

#print axioms FieldBasis.Realized
#print axioms FieldBasis.Realized.ext
#print axioms FieldBasis.Realized.named_iff
#print axioms FieldBasis.Realized.theories_iff
#print axioms FieldBasis.Background
#print axioms FieldBasis.background
#print axioms FieldBasis.Background.build
#print axioms FieldBasis.lattice_iff

end FieldBasis
end
