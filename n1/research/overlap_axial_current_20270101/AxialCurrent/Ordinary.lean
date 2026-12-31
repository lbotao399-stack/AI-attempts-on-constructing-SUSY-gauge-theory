import AxialCurrent.Inputs
import FixedWords.Theory

/-! Adapted from TraceSpin.Ordinary at the pinned commit. Keep the same programme and derive the axial variation from the two remaining equations and a level bound. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace AxialCurrent

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open LatticeDag.Ordered in
theorem assemble (h : DottedOpen P op D X n o) (g : Grid D) (renorm : OneMap.Renorm X D) :
    Comparisons P D X o := by
  have hC := renorm.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have many : FieldNodes.ManyFields D := many_N (D := o.notes D) hz h.contact.zero h.manyFields
  have mass : MassComparison P.R (tiedScalar P.R D) D :=
    mass_N (D := o.notes D) h.contact.massive h.contact.zero h.massComparison
  have refl : ReflectionPositive D := reflection_N (D := o.notes D)
    (fun μ V hV => by obtain ⟨S, h1, h2, h3⟩ := hC.orbit V hV; exact h2 _ (h3 μ V h1))
    h.contact.zero h.reflectionPositive
  have shift := gridTranslation_of_raw (LatticeMove.gridTranslation_raw D g) renorm.shift.translation
  have bound := bounded_many many
  have sc := tiedScalar_smul P.R D hs
  have nz := LatticeMap.vacuumNonzero P
  exact ⟨⟨g, hC, shift, refl, many, mass⟩,
    near_mean nz hC.span h.contact.massive (bounded_mass sc hs mass bound),
    massZero_of_near (atZero_eq renorm.atZero) (near_massZero nz (vac_zero P) hC.span sc hs mass bound)⟩

theorem reconstruct (h : DottedOpen P op D X n o) (b : Comparisons P D X o)
    (ren : OneMap.Renorm X D) (choice : Energy.Choice P.tr) (li : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) :
    ∃ G, Geometry P op o G := by
  have g := b.basis.grid
  have mesh := Recon.latticeTranslation P.R
  have seam := seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) ren.shift.translation
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have rot := wordRotation_of_ordered b.near (h.wordRotation choice box)
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation (opsOf op) ren.fields rot (kernel b.basis seam mesh rot)
  have w : Words P op o G := ⟨separatedWordsO b.near sw, sm⟩
  have lr := h.latticeRotations G w choice box q.maps
  have labels := Recon.Quarter.rotationsOnLabels lr co
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [ren.reflection, ren.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (ren.reflection 0)
  have pt := pointFunctions sw sm ren.fields labels.full_turn
  have tr := translations_A b.basis mesh pt
  have ro := rotations_fixed b.basis mesh hθ pt adj co labels
  have rp := positivity_fixed b.basis seam mesh adj pt ro
  have bd := board_bound P ⟨opsOf op, G⟩ _ _ b.basis seam adj pt tr rp b.basis.many
  exact ⟨G, w, ⟨pt, tr, ro, h.derivatives G w, rp, bd⟩, labels, lr⟩

variable {G : Selection P.R → Points}

theorem realize (h : DottedOpen P op D X n o) (li : ListConditions n) (geo : Geometry P op o G) :
    ∃ t, Theories P op n o G t := by
  have f := geo.facts
  have c := Recon.closedLeaves
  have B : ∀ s : Selection P.R, ∃ M, Built s.S (G s) (opsOf op s) M := fun s =>
    built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap
      ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  obtain ⟨t, a, b, d⟩ := exists_limits (E := ⟨opsOf op, G⟩) B (fun _ => rfl)
    geo.labels.full_turn li.mirror (Ordered.descends_of_half geo.words.words f B h.wardBeside)
  exact ⟨t, geo.words, a, b, d⟩

end AxialCurrent

#print axioms AxialCurrent.assemble
#print axioms AxialCurrent.reconstruct
#print axioms AxialCurrent.realize
