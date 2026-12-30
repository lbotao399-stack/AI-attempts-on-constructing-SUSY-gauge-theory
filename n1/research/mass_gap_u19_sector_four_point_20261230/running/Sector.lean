import SectorRunning.Access

/-! A mixture with the smooth short-distance table has logarithmic running in almost every component. -/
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

theorem Batch.ae (B : Batch M) (hap : Approximation) (hp : TwoPoint)
    (hf : Fields M.T) (hs : M.T.U.SpectrumIn forwardCone)
    (hc : ∀ k v, Continues M.T (fun i => M.read (v i)) (M.W k v))
    (hdim : M.T.dim 6 = (Label.dim 6).map M.read)
    (hd : Decomposes D) (h : Fits B (integrals M)) :
    ∀ᵐ a ∂D.μ, LogRunning (D.F a).theory := by
  let K := hp.kernels D
  obtain ⟨p,hp',hlim⟩ := common_readout hd (B.read hap hf hs hc hd K) h.1 h.2
  filter_upwards [hd.operators,hlim] with a ho ha
  let G := K a ho
  let U : Six → (D.F a).theory.L := B.A.fields
  let Y := fun f n => G.observed U (B.tests f (p n))
  apply cyclic (G.data U) (B.A.filtered hdim) (B.l.sub hp'.tendsto_atTop)
    (fun n => B.r (p n)) (fun n => B.fits (p n)) Y
  · intro f n
    exact G.encloses U B.A.real _
  · intro f t i j k side
    have hl := ha (f,t,i,j,k,side)
    have he (n : ℕ) : Y f n t i j k side =
        (B.sample (p n) (f,t,i,j,k,side)).sector K a := by
      exact congrFun (congrFun (congrFun (congrFun (congrFun
        (B.component K a ho f (p n)).symm t) i) j) k) side
    simp only [he]
    exact hl

#print axioms SectorRunning.Batch.ae

end SectorRunning
end
