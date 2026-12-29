import CommonRing.BandWard

/-! Recover both chiralities of the physical charge action from the origin blocks of the given registry. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2600000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (G : ActualRNU18Registry J W Λ) (q bar : Fin 2 → Module.End ℂ W)

structure RegistryWard : Prop where
  parity : ∀ i, G.F.parity i = i.1
  left : ∀ a p w, BandWard (G.Q a) (G.B a)
    (G.F.point (p,w)).form (G.F.point (!p,q a w)).form p
  right : ∀ a p w, BandWard (G.B a) (G.Q a)
    (G.F.point (p,w)).form (G.F.point (!p,bar a w)).form p

variable {G q bar}

def RegistryWard.labels (h : RegistryWard G q bar) : ActualOperators8Labels G.sector.fields where
  qLabel a i := (!i.1,q a i.2)
  barLabel a i := (!i.1,bar a i.2)
  qParity a i := (h.parity _).trans (congrArg (!·) (h.parity i).symm)
  barParity a i := (h.parity _).trans (congrArg (!·) (h.parity i).symm)
  qIdentity a i f hf := by
    have hp : G.sector.fields.parity i = i.1 := h.parity i
    rw [hp]
    exact origin_ward G.sector (G.Q a).act (G.B a).act (G.sector.fields.susy.adj_bar a)
      (G.sector.charge a) (G.sector.chargeAdj a) i (!i.1,q a i.2) i.1
      (band_ward_origin _ _ _ _ _ (h.left a i.1 i.2)) f hf
  barIdentity a i f hf := by
    have hp : G.sector.fields.parity i = i.1 := h.parity i
    rw [hp]
    exact origin_ward G.sector (G.B a).act (G.Q a).act (G.sector.fields.susy.adj a)
      (G.sector.chargeAdj a) (G.sector.charge a) i (!i.1,bar a i.2) i.1
      (band_ward_origin _ _ _ _ _ (h.right a i.1 i.2)) f hf

#print axioms XuGap.NativeSchwartz.RegistryWard
#print axioms XuGap.NativeSchwartz.RegistryWard.labels
end XuGap.NativeSchwartz
