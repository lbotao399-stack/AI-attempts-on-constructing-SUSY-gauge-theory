import ActualCompoundPhysicalDirectMesh432

/-! Actual physical signed site channel is a genuine bijection,
used to reindex the same field's physical site sum exactly once. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N:ℕ+}

theorem actualSignedSiteInverse432 (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (x:Paper.Lattice N):
    actualOrdinarySignedSite center (actualHistorySignedInverse432 h)
      (actualOrdinarySignedSite center h x)=x:=by
  funext j
  unfold actualOrdinarySignedSite actualHistorySignedInverse432
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply]
  by_cases hj:h.2 j <;> simp [hj,Equiv.symm_apply_apply] <;> ring

theorem actualSignedSiteInverseRight432 (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (x:Paper.Lattice N):
    actualOrdinarySignedSite center h
      (actualOrdinarySignedSite center (actualHistorySignedInverse432 h) x)=x:=by
  funext j
  unfold actualOrdinarySignedSite actualHistorySignedInverse432
  simp only [Equiv.symm_symm,Equiv.apply_symm_apply]
  by_cases hj:h.2 (h.1.symm j) <;> simp [hj,Equiv.apply_symm_apply] <;> ring

def actualPhysicalSignedSiteEquiv432 (center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel):
    Equiv.Perm (Paper.Lattice N) where
  toFun:=actualOrdinarySignedSite center h
  invFun:=actualOrdinarySignedSite center (actualHistorySignedInverse432 h)
  left_inv:=actualSignedSiteInverse432 center h
  right_inv:=actualSignedSiteInverseRight432 center h

theorem actualPhysicalSignedMeshInner432 (m n:LiftVector)(c:ℤ)(h:ActualOrdinaryStationaryChannel):
    (∑x:Paper.Lattice N,star (actualPhysicalCenteredMeshWave432 N
      (actualPhysicalSignedMeshIndex432 h m) c x)*
      actualPhysicalCenteredMeshWave432 N (actualPhysicalSignedMeshIndex432 h n) c x)=
    ∑x:Paper.Lattice N,star (actualPhysicalCenteredMeshWave432 N m c x)*
      actualPhysicalCenteredMeshWave432 N n c x:=by
  simp_rw [←actualPhysicalSignedSiteMesh432]
  exact (actualPhysicalSignedSiteEquiv432 (fun _=>(c:ZMod N.val)) h).sum_comp _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalSignedMeshInner432
