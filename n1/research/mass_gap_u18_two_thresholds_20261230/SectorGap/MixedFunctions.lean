import SectorGap.Suppliers

/-!
# Lattice facts for any consistent separated functions

Adapt LatticeOpen.facts_of_words (Act.lean at the pinned revision)
to WindowLattice and the delayed rank test. The proof is needed for
each admissible G in the limit supplier, including one different from
the witness chosen by UV.functions.
-/

noncomputable section
open Filter Matrix Function GoT GoT.Theory LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
namespace SectorGap.MixedSupply

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem all_functions (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o)
    (p : ∀ G, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ →
      SmoothPoints (P := P) ⟨opsOf op, G⟩ → PointInputs P ⟨opsOf op, G⟩ n)
    {G : Selection P.R → Points} (sw : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩)
    (sm : SmoothPoints (P := P) ⟨opsOf op, G⟩) : LatticeFacts P ⟨opsOf op, G⟩ := by
  obtain ⟨G₀,w₀,s₀,build⟩ := UV.functions choice g l
  have f₀ := build (Suppliers.points (p G₀ w₀ s₀))
  have co : ∀ s, Turns (G s) (opsOf op s) := by
    intro s k A B hA hB x y hx hy V
    obtain ⟨R,hR⟩ := LatticeDag.Xi.exists_rotation A B hA hB
    have t : y = fun j => R (x j) := funext fun j =>
      LatticeDag.Xi.euc_inj ((hy j).trans (hR _).symm)
    have inj : Injective y := t ▸ R.injective.comp hx
    rw [points_unique sw w₀ sm s₀ s k _ inj,points_unique sw w₀ sm s₀ s k V hx]
    exact (f₀.rot s).covariant k A B hA hB x y hx hy V
  have b := bounds_of_ordered l.renorm ⟨g,l.translation⟩ l.contact l.filled l.reflection l.mass
  have near := near_of_ordered l.renorm l.contact l.many l.mass
  have many : ManyFields D := Ordered.manyFields_of_ordered (D := o.notes D)
    (fun i N V => (l.renorm.conventions.linear i N V).map_zero) l.contact.zero l.many
  have seam := seamTranslation_of_raw g l.seam l.renorm.shift.translation
  have invol : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [l.renorm.reflection,l.renorm.reflection,Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (l.renorm.reflection 0)
  have a := Suppliers.points (p G sw sm)
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have q := a.labels choice box
  have pt := pointFunctions (Ordered.separatedWords_of_ordered near sw) sm l.renorm.fields q.full_turn
  have rot := rotations_of_labels b l.mesh invol pt adj co q
  have refl := reflectionPositivity b seam l.mesh adj pt rot
  exact LatticeLeaves.facts ⟨pt,translations b l.mesh pt,rot,a.der,refl,l.seam,many,a.chess⟩
    b l.renorm.shift.translation adj

end SectorGap.MixedSupply

#print axioms SectorGap.MixedSupply.all_functions
