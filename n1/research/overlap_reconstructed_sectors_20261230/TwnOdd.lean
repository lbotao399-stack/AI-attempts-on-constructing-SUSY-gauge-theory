import TwnForm

/-!
# Both supercharges are fixed on all smooth vectors by the vacuum and the labelled variations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {F G : Sector T} {U : F.H ≃ₗᵢ[ℂ] G.H}

theorem q_on_packet (z : Charges F.theory) (α : Fin 2) (X : Combo T) :
    vec F (SectorCharge.dc α X) = F.Q α (vec F X) :=
  SectorCharge.der_at (F := F) (q := F.Q α) (z.charge_vacuum α).1
    (fun V u => sub_eq_iff_eq_add.mp (z.variation α V u).1) X

theorem qb_on_packet (z : Charges F.theory) (α : Fin 2) (X : Combo T) :
    vec F (SectorCharge.db α X) = F.Qb α (vec F X) :=
  SectorCharge.der_at (F := F) (q := F.Qb α) (z.charge_vacuum α).2
    (fun V u => sub_eq_iff_eq_add.mp (z.variation α V u).2) X

theorem qb_form (z : Charges F.theory) (α : Fin 2) (v : F.U.smooth) (X : Combo T) :
    ⟪pkt F X,(F.Qb α v : F.H)⟫_ℂ = (-1 : ℂ) * ⟪pkt F (SectorCharge.dc α X),(v : F.H)⟫_ℂ := by
  unfold pkt
  rw [neg_one_mul,q_on_packet z]
  exact z.charge_star α v (vec F X)

theorem q_form (z : Charges F.theory) (α : Fin 2) (v : F.U.smooth) (X : Combo T) :
    ⟪pkt F X,(F.Q α v : F.H)⟫_ℂ = (-1 : ℂ) * ⟪pkt F (SectorCharge.db α X),(v : F.H)⟫_ℂ := by
  unfold pkt
  rw [neg_one_mul,qb_on_packet z]
  have i := congrArg conj (z.charge_star α (vec F X) v)
  rw [map_neg,inner_conj_symm,inner_conj_symm] at i
  exact neg_eq_iff_eq_neg.mp i.symm

theorem sends_charges (h : LabelSpaces T) (f : Fields F.theory)
    (s : Sends F G U) (a : Charges F.theory) (b : Charges G.theory)
    (α : Fin 2) (v : F.U.smooth) (w : G.U.smooth) (d : U v = w) :
    U (F.Q α v) = G.Q α w ∧ U (F.Qb α v) = G.Qb α w :=
  ⟨transport_forms h f s d (SectorCharge.db α) (-1) (q_form a α v) (q_form b α w),
    transport_forms h f s d (SectorCharge.dc α) (-1) (qb_form a α v) (qb_form b α w)⟩

#print axioms ReconstructedSectors.q_on_packet
#print axioms ReconstructedSectors.qb_on_packet
#print axioms ReconstructedSectors.qb_form
#print axioms ReconstructedSectors.q_form
#print axioms ReconstructedSectors.sends_charges
end ReconstructedSectors
