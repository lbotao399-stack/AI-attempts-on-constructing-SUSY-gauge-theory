import ChargeLimit.APWilson

/-! Both Wilson vertices on a one-direction color probe. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

theorem along (cut : Lattice N) (i : Fin 4) (f : Sites N) :
    Along cut (probe i f) (hit cut i (first f)) (hit cut i (second f)) := by
  let F (j : Fin 4) (t : ℝ) := term j (hopping cut (Tree.lift (probe i f) t) j)
  let vertex (X : FieldOp N) (j : Fin 4) := if j = i then hit cut i X else 0
  have hh (j : Fin 4) (_ : j ∈ Finset.univ) :
      Jet (F j) (term j (T cut j)) (vertex (first f) j) (vertex (second f) j) := by
    by_cases h : j = i
    · subst j
      simp only [vertex,if_true]
      exact term_jet cut i f
    simp only [F,other h,vertex,if_neg h]
    exact Jet.const _
  have p := (Jet.const (-1:FieldOp N)).add (Jet.sum hh)
  simp only [vertex,Finset.sum_ite_eq',Finset.mem_univ,if_true,zero_add] at p
  exact p

end ChargeLimit.Screening
