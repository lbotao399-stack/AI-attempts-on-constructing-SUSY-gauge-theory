import Recon.Proof.KernelInsert
import Recon.Stmt.DilationNodes

/-! # D1: the flux beside a field at the point `0` -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow

variable {T : Theory}

/-- The functions of a shell are separated from the word and from the point `0`. -/
theorem Shell.good {l : Word T.L} {F : Test} (g : Good l) (h : Hole l F) (μ ν : Fin 4) :
    SepA (Decay.xT ν (partialT μ F) :: tests l) ∧ (0 : E4) ∉ tsupport (Decay.xT ν (partialT μ F)) := by
  obtain ⟨c, o, d⟩ := h
  have s := (Decay.xT_support ν (partialT μ F)).trans (partial_support μ F)
  refine ⟨sepA_cons.2 ⟨⟨c.of_isClosed_subset (isClosed_tsupport _) s, fun f hf => (d f hf).mono_left s⟩, g.1⟩, fun z => ?_⟩
  obtain ⟨O, hO, oO, zO⟩ := eventually_nhds_iff.1 o
  exact Set.disjoint_left.1 (partial_away (μ := μ) oO hO) (Decay.xT_support ν _ z) zO

/-- **D1.** -/
theorem fluxPoint : FluxPoint := by
  intro T K ω cl rep l F g h
  have fr (μ ν) : ∀ f ∈ tests ((T.Θ μ ν, Decay.xT ν (partialT μ F)) :: l), (0 : E4) ∉ tsupport f := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (Shell.good g h μ ν).2
    · exact g.2 f hf
  choose a _ ha using fun μ ν => Regular.one_of_insert Regular.point_insert cl rep
    ((T.Θ μ ν, Decay.xT ν (partialT μ F)) :: l) (Shell.good g h μ ν).1
  refine ⟨∑ μ, ∑ ν, a μ ν 0, fun u e he => ?_⟩
  simp only [LinearMap.sum_apply]
  exact tendsto_finset_sum _ fun μ _ => tendsto_finset_sum _ fun ν _ => ha μ ν 0 (fr μ ν) u e he

example : FluxPoint := fluxPoint

end Recon.Flow
