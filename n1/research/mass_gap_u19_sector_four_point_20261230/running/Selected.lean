import SectorRunning.Tests
import SectorRunning.Simultaneous

/-! Apply the compact approximation to the mixture and to each admissible sector. -/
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

abbrev Kernels (D : Decomposition T) :=
  ∀ a, Operators (D.F a).theory → Two (D.F a).theory

def TwoPoint.kernels (h : TwoPoint) (D : Decomposition T) : Kernels D :=
  fun a ha => Classical.choice (h (D.F a).theory ha.fields ha.relativity.spectrum)

def sectorSmear (K : Kernels D) (P : PairProfile) (v w : T.L) (a : D.Λ) : ℂ :=
  if ha : Operators (D.F a).theory then smear ((K a ha).G v w) P.f else 0

theorem sector_read {D : Decomposition M.T} (ha : Approximation)
    (hf : Fields M.T) (hs : M.T.U.SpectrumIn forwardCone)
    (hc : ∀ k v, Continues M.T (fun i => M.read (v i)) (M.W k v))
    (hd : Decomposes D) (K : Kernels D) (P : PairProfile)
    (v w : Label) (hv : M.T.star (M.read v) = M.read w)
    (hw : M.T.star (M.read w) = M.read v) :
    Readout D (sectorSmear K P (M.read v) (M.read w))
      (integrals M 2 ![v,w] P.f) (integrals M 4 (twice v w) P.doubled).re := by
  obtain ⟨g,hg,h⟩ := ha P
  have hp : (fun i => M.read (![v,w] i)) = ![M.read v,M.read w] := by
    funext i; fin_cases i <;> rfl
  have hq : (fun i => M.read (twice v w i)) = twice (M.read v) (M.read w) := by
    funext i; fin_cases i <;> rfl
  have hu := (h _ hf hs).1 _ _ (hc 2 ![v,w])
  have h₂ := (h _ hf hs).2 _ _ (hc 4 (twice v w))
  rw [hp] at hu
  simp only [hq,adjoint_pair hv hw] at h₂
  refine ⟨fun n => listOf M.T ![M.read v,M.read w] (g n),
    fun n => bounded_pair _ _ (hg n), hu, (Complex.continuous_re.tendsto _).comp h₂, ?_⟩
  filter_upwards [hd.operators] with a ho
  rw [sectorSmear,dif_pos ho]
  exact (h _ ho.fields ho.relativity.spectrum).1 _ _ ((K a ho).cont _ _)

#print axioms SectorRunning.Kernels
#print axioms SectorRunning.TwoPoint.kernels
#print axioms SectorRunning.sectorSmear
#print axioms SectorRunning.sector_read

end SectorRunning
end
