import XuGap.OriginalRNPhysicalLorentzBound851
import Mathlib.Topology.Sequences
namespace XuGap
noncomputable section
open Set Filter Topology
variable {L I:Type} [TopologicalSpace L] [FrechetUrysohnSpace L]
 (g:I→L) (hg:DenseRange g)
 (G:L→FourMomentum→L[ℝ]FourMomentum) (hG:Continuous G)
include hg hG in
theorem originalRNPhysicalDenseLorentz851 (l:L):
    ∃ e:ℕ→I,∃ q:ℝ,Tendsto (g ∘ e) atTop (𝓝 l) ∧ 0≤q ∧ EnergyLipschitz (G l) q ∧
      ∀ n,EnergyLipschitz (G (g (e n))) q:=by
  obtain ⟨x,hx,hxt⟩:=mem_closure_iff_seq_limit.mp (show l∈closure (range g) from
    hg.closure_range ▸ mem_univ l)
  choose e he using hx
  have ht:Tendsto (g ∘ e) atTop (𝓝 l):=by
    have hh:g ∘ e=x:=funext he
    rw [hh];exact hxt
  let q:=‖G l‖+1
  have hT:=((hG.continuousAt.tendsto.comp ht).norm).eventually (Iio_mem_nhds (show ‖G l‖<q by unfold q;linarith))
  obtain ⟨N,hN⟩:=eventually_atTop.mp hT
  refine ⟨fun n=>e (n+N),q,ht.comp (tendsto_add_atTop_nat N),by unfold q;positivity,
    originalRNLorentzNormLipschitz851 (G l) q (by unfold q;linarith),?_⟩
  intro n
  exact originalRNLorentzNormLipschitz851 (G (g (e (n+N)))) q (le_of_lt (hN (n+N) (Nat.le_add_left N n)))
#print axioms originalRNPhysicalDenseLorentz851
end
end XuGap
