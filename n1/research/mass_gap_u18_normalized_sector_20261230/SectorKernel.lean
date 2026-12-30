import LatticeDag.FieldNodes

/-! For the mixed nullity upper bound we need only one fibre of the
same disintegration. Compare FieldNodes.fieldsInSectors_of_leaves.
Neither the sector Gram limit nor disintegration is inferred here. -/
noncomputable section
open MeasureTheory Filter GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology InnerProductSpace
namespace PhysicalSector

variable {P : Programme}

/-- The mixed kernel is invisible to every probe in every fibre. -/
theorem kernel_of_sector (s : Selection P.R) (en : EnergyZero (P.limit s).T)
    (D : Decomposition (P.limit s).T) (hd : Decomposes D)
    (sectors : SectorFreeLimit P) (n : ℕ) :
    finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) ≤
      finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  haveI := D.prob
  obtain ⟨a, lim⟩ := (sectors s en D hd).exists
  obtain ⟨_, T, m, _, h, Γ, _, _, _, _, _, limit, detects⟩ := lim n
  refine rank_dim (J := Label.dim n) _ _ T (fun q W => ∑ b,
    (innerₛₗ ℂ ((D.F a).field ((P.limit s).read (T q W)) (h q b) (D.F a).Ω : (D.F a).H)) ∘ₗ
    (D.F a).U.smooth.subtype ∘ₗ LinearMap.applyₗ (D.F a).Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ
    (D.F a).field ∘ₗ (P.limit s).read ∘ₗ (Label.dim n).subtype ∘ₗ T q) Γ ?_ (fun W V => ?_)
    fun V zero => detects V (zero V)
  · intro q W V hV
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [LinearMap.mem_ker.mp hV]
  · simp only [LinearMap.sum_apply]
    exact limit V W

theorem mixed_nullity (en : P.VacuumEnergyZero) (dis : Disintegration)
    (clauses : ∀ s, EnergyZero (P.limit s).T → LabelClauses (P.limit s).T ∧ Operators (P.limit s).T)
    (sectors : SectorFreeLimit P) : P.NullFields := by
  intro s n
  obtain ⟨l, op⟩ := clauses s (en s)
  obtain ⟨D, hd⟩ := dis _ l.spaces l.rotations l.charges op
  exact kernel_of_sector s (en s) D hd sectors n

#print axioms PhysicalSector.kernel_of_sector
#print axioms PhysicalSector.mixed_nullity
end PhysicalSector
