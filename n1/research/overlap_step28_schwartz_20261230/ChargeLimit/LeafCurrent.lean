import ChargeLimit.LeafProduct
import ChargeLimit.CloverCurrent

/-! Linearized insertions of the two actual clover currents and the forward current in Paper.Step24. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

/-- Insert a physical three-color tensor in either matrix order. -/
def currentTerm (z y : ℂ) (F : Adapter.Colors) (x : Sites N) (μ α : Fin 4) : Grassmann N :=
  ∑ i, ∑ j, ∑ r, Physical.Frames.block z y (gamma i) (gamma j) (gamma μ) α r •
    ∑ a, F i j a • gluino (x,r,a)

def forward (D : Links (N*2)) (x : Sites N) : Adapter.Colors :=
  fun i j a => curl (D a) i j (fineSite x)

theorem Tangent.raw (h : Tangent u D) (x : Sites N) (i j : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => fieldStrength (u t) x i j a)
      ((-1/2:ℂ) * forward D x i j a) 0 :=
  color (h.plaquette (fineSite x) i j) a

theorem Tangent.clover_current (h : Tangent u D) (φ : Grassmann N →ₗ[ℂ] ℂ)
    (z y : ℂ) (x : Sites N) (μ α : Fin 4) :
    HasDerivAt (fun t => φ (Clover.current z y x μ α (u t)))
      (φ (currentTerm z y ((-1/2:ℂ) • measured D x) x μ α)) 0 := by
  simp only [Clover.current,Clover.letter,currentTerm,map_sum,map_smul,Pi.smul_apply,smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun r _ => HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_sum fun a _ => (h.clover x i j a).mul_const _

theorem Tangent.paper_current (h : Tangent u D) (φ : Grassmann N →ₗ[ℂ] ℂ)
    (x : Sites N) (μ α : Fin 4) :
    HasDerivAt (fun t => φ (Paper.current x μ α (u t)))
      (φ (currentTerm 1 0 ((-1/2:ℂ) • forward D x) x μ α)) 0 := by
  simp only [Paper.current,latticeField,currentTerm,Physical.Frames.block,one_smul,zero_smul,
    add_zero,map_sum,map_smul,Pi.smul_apply,smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun r _ => HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_sum fun a _ => (h.raw x i j a).mul_const _

end ChargeLimit.Tree
