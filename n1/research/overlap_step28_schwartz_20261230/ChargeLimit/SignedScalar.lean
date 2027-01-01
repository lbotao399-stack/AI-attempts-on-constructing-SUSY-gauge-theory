import ChargeLimit.SignedUndivided

/-! Scalar replacement inside the full finite signed expectation, even in the presence of massless zeros. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Dispersion (probe)

def insert (u : Component N → ℂ) (O : Equation.Mark N) (U : GaugeField (N*2)) :=
  O U * external u (fermionLinks U)

def scalar (u : Component N → ℂ) (X : Grassmann N) :=
  probe u X • (1:Grassmann N)

def scalarMap (u : Component N → ℂ) : Grassmann N →ₗ[ℂ] Grassmann N where
  toFun := scalar u
  map_add' := by intro X Y; rw [scalar,scalar,scalar,map_add,add_smul]
  map_smul' := by intro s X; rw [scalar,scalar,map_smul,smul_assoc]; rfl

lemma scalar_tame {O : Equation.Mark N} {w : Weight N}
    (h : Tame (Equation.weight w O)) (u : Component N → ℂ) :
    Tame (Equation.weight w (fun U => scalar u (O U))) := by
  have he : Equation.weight w (fun U => scalar u (O U)) =
      fun U => scalarMap u (Equation.weight w O U) := by
    funext U
    rw [Equation.weight,Equation.weight,map_smul]
    rfl
  rw [he]
  exact h.map _

lemma scalar_inv {O : Equation.Mark N} (h : TreeHaar.Invariant O) (u : Component N → ℂ) :
    TreeHaar.Invariant (fun U => scalar u (O U)) := fun U => congrArg (scalar u) (h U)

theorem scalar_identity (hc : IsCutoff c) (hb : β ≠ 0)
    (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    let O := Tree.response β hc v w x α
    let f := integrand (opposite N) (wilsonFamily N β hc)
    f (insert u O) U = f (fun U => scalar u (O U)) U := by
  intro O f
  by_cases hn : wilsonWeight β c U = 0
  · change (wilsonWeight β c U:ℂ) * _ = (wilsonWeight β c U:ℂ) * _
    rw [hn,Complex.ofReal_zero,zero_mul,zero_mul]
  have hr := (wilsonFamily N β hc).regular U hn
  change _ * frame (fermionLinks U) (external u (fermionLinks U)) (O U) =
    _ * berezinOn (Push.G (opposite N) (fermionLinks U) * scalar u (O U))
  rw [show frame (fermionLinks U) (external u (fermionLinks U)) (O U) =
      vacuum (fermionLinks U) * probe u (O U) from undivided_response hc hb u v w x α U hr,
    scalar,mul_smul_comm,mul_one,map_smul,smul_eq_mul,mul_comm (probe _ _)]
  rfl

end Signed

end ChargeLimit.Thermal
