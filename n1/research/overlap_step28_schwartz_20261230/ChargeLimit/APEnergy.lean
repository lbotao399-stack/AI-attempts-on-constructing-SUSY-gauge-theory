import ChargeLimit.APKernel
import ChargeLimit.TreeAction

/-! Conventional single-orientation Wilson action for the same period as the fermions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

abbrev Plaq (N : ℕ+) := Lattice N × Fin 4 × Fin 4
def planes (N : ℕ+) : Finset (Plaq N) := Finset.univ.filter fun p => p.2.1 < p.2.2

def bare (U : GaugeField N) :=
  ∑ p ∈ planes N, Force.energy (Paper.plaquette U p.1 p.2.1 p.2.2)

lemma bare_eq (U : GaugeField (N*2)) : bare U = Force.action U := rfl

def circulation (D : Tree.Links N) (p : Plaq N) : Tree.Vec :=
  fun a => Whitney.curl (D a) p.2.1 p.2.2 p.1

lemma total (D : Tree.Links N) :
    2 * (∑ p ∈ planes N, Tree.lengthSq (circulation D p)) = Tree.kinetic D := by
  simp only [Tree.lengthSq,circulation,Tree.kinetic]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Tree.plane,planes,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split <;> simp [*,Whitney.mass]

lemma bare_cost (A : Tree.Links N) :
    Tendsto (fun t => bare (Tree.lift A t) / t^2) (𝓝[≠] 0) (𝓝 (Tree.kinetic A / 16)) := by
  have hh (p : Plaq N) (_ : p ∈ planes N) :
      Tendsto (fun t => Force.energy
        (Paper.plaquette (Tree.lift A t) p.1 p.2.1 p.2.2) / t^2) (𝓝[≠] 0)
        (𝓝 (Tree.lengthSq (circulation A p) / 8)) :=
    Tree.face ((Tree.lifted A).plaquette _ _ _)
  have he := tendsto_finsetSum (planes N) hh
  rw [← Finset.sum_div,show (∑ p ∈ planes N, Tree.lengthSq (circulation A p)) / 8 =
    Tree.kinetic A / 16 by rw [← total]; ring] at he
  simpa only [bare,Finset.sum_div] using he

end ChargeLimit.Screening
