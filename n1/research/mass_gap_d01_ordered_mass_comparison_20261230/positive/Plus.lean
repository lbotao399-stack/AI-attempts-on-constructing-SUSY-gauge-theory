import PositiveMass.Bilinear

/-! The normalized plus clause implies the positive-mass PlusField with the original phase. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {L : Selection D.R → Mixture} {Y : Xi.Auxiliary (keep D.R L)}
variable {P : Programme} {U : Xi.Auxiliary P}

theorem plus_field (h : OneMap.PlusClause U) (he : U.R0 = P.R)
    (hp : Xi.PhiIsPlus P) : Xi.PlusField U := by
  obtain ⟨c,hc,V,hv,hex⟩ := h
  intro s hE
  have hk : (c⁻¹ • V : Label).1 = classicalZero.mkQ Xi.plusRaw := by
    change c⁻¹ • V.1 = _
    rw [hv, inv_smul_smul₀ hc]
  obtain ⟨z,hz,hph⟩ := hp s hE _ hk
  refine ⟨c*z,V,mul_ne_zero hc hz,?_,plus_in_A hex he s⟩
  rw [mul_smul,← hph,← map_smul, smul_inv_smul₀ hc]

theorem magnetic_field (h : OneMap.Renorm Y (origin D))
    (hp : passes D.mean (withMeans X)) (hφ : Xi.PhiIsPlus (keep D.R L)) :
    Xi.PlusField (magnetic D Y (rebuild (centred_plain hp) L).limit) := by
  let u := centred_plain hp
  refine plus_field (magnetic_renorm h _).plus rfl ?_
  exact fun s => hφ (selections u.corr s)

#print axioms PositiveMass.plus_field
#print axioms PositiveMass.magnetic_field

end PositiveMass
end
