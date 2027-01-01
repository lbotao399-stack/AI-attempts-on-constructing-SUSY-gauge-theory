import ChargeLimit.LeafRegular
import ChargeLimit.LeafProduct

/-! The unprojected spin equation at every spin output and every algebraic probe of the full Grassmann insertion. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} {β : ℝ}

lemma Tangent.letter (h : Tangent u D) (hc : IsCutoff c)
    (φ : Grassmann N →ₗ[ℂ] ℂ) (p : Component N) :
    ContinuousAt (fun t => φ (Center.row (Center.operator (u t)) p)) 0 := by
  simp only [Center.row,map_sum,map_smul,smul_eq_mul]
  apply tendsto_finsetSum
  exact fun q _ => (h.entry hc p q).tendsto.mul tendsto_const_nhds

theorem Tangent.spin_mark (h : Tangent u D) (hc : IsCutoff c)
    (φ : Grassmann N →ₗ[ℂ] ℂ) (x : Sites N) (α : Fin 4) :
    HasDerivAt (fun t => φ (Adapter.spin (Adapter.physical (u t) x) (Center.operator (u t)) x α))
      (φ (Adapter.spin (measured D x) (Center.operator 1) x α)) 0 := by
  rw [← h.cold]
  simp only [Adapter.spin,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun r _ =>
    first_product (h.contraction x α r a) (cold_contraction h x α r a)
      (h.letter hc φ (x,r,a))

theorem Tangent.spin_row (h : Tangent u D) (hc : IsCutoff c) (hb : β ≠ 0)
    (φ : Grassmann N →ₗ[ℂ] ℂ) (x : Sites N) (α : Fin 4) :
    HasDerivAt (fun t => φ ((4/(β:ℂ)) • Equation.spinRow β x α (u t)))
      (φ (-Adapter.spin (measured D x) (Center.operator 1) x α)) 0 := by
  rw [map_neg]
  refine (h.spin_mark hc φ x α).neg.congr_of_eventuallyEq ?_
  filter_upwards [h.regular hc] with t ht
  rw [Adapter.spin_normalized hb _ _ ht,map_neg]
  rfl

end ChargeLimit.Tree
