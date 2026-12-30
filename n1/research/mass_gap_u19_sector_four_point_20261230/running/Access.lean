import SectorRunning.Observations

/-! A reading in each admissible component is the limit of the same compact products. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {D : Decomposition M.T}

theorem Batch.read (B : Batch M) (ha : Approximation)
    (hf : Fields M.T) (hs : M.T.U.SpectrumIn forwardCone)
    (hc : ∀ k v, Continues M.T (fun i => M.read (v i)) (M.W k v))
    (hd : Decomposes D) (K : Kernels D) (n : ℕ) (j : Index) :
    Readout D ((B.sample n j).sector K) ((B.sample n j).first (integrals M))
      ((B.sample n j).second (integrals M)) := by
  rcases j with ⟨f,t,p,q,i,u⟩
  have he := B.A.adjoint (B.l.d f n) p q i
  exact sector_read ha hf hs hc hd K ((B.tests f n).row t u) _ _ he.1 he.2

theorem Batch.component (B : Batch M) (K : Kernels D) (a : D.Λ)
    (ha : Operators (D.F a).theory) (f : Bool) (n : ℕ) :
    unpack (fun j => (B.sample n j).sector K a) f =
      (K a ha).observed B.A.fields (B.tests f n) := by
  funext t p q i u
  have he := B.A.adjoint (B.l.d f n) p q i
  simp only [unpack,sample,Probe.sector,sectorSmear,dif_pos ha,Two.observed]
  rw [← he.2]
  simp only [ket,map_mix,Axes.fields]
  rfl

#print axioms SectorRunning.Batch.read
#print axioms SectorRunning.Batch.component

end SectorRunning
end
