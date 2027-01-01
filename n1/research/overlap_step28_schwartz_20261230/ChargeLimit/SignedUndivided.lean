import ChargeLimit.SignedPlane

/-! Amputation before division, valid also on the zero set of the massless Pfaffian. -/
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

def exterior (V : GaugeField N) (X : Grassmann N) : Grassmann N →ₗ[ℂ] ℂ :=
  berezinOn.comp ((LinearMap.mulLeft ℂ (Push.G (opposite N) V)).comp (LinearMap.mulLeft ℂ X))

lemma exterior_eq (V : GaugeField N) (X B : Grassmann N) :
    exterior V X B = frame V B X := rfl

lemma frame_row (h : Regular V) (p q : Component N) :
    frame V (Center.row (matrix V) p) (gluino q) = if p = q then vacuum V else 0 := by
  rw [frame_apply,parts h,Adapter.entry]
  split
  · rw [mul_one]; rfl
  rw [mul_zero,map_zero]

theorem undivided_letter (h : Regular V) (u : Component N → ℂ) (q : Component N) :
    frame V (external u V) (gluino q) = vacuum V * probe u (gluino q) := by
  rw [← exterior_eq,external,map_sum,Dispersion.probe_letter]
  simp [map_smul,exterior_eq,frame_row h,smul_eq_mul,mul_ite,mul_comm]

lemma undivided_row (h : Regular V) (u : Component N → ℂ)
    (v w : ℂ) (g : Fin 4 → Fin 3 → ℝ) (F : Adapter.Colors) (D : FieldOp N)
    (x : Lattice N) (α : Fin 4) :
    let X := v • Adapter.row x α g + w • Adapter.spin F D x α
    frame V (external u V) X = vacuum V * probe u X := by
  let L := vacuum V • probe u
  have he (q : Component N) : frame V (external u V) (gluino q) = L (gluino q) :=
    undivided_letter h u q
  intro X
  change _ = L X
  simp only [X,Adapter.row,turnField,Adapter.spin,Center.row,map_sum,map_add,map_smul,he]

theorem undivided_response (hc : IsCutoff c) (hb : β ≠ 0)
    (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) (hr : Regular (fermionLinks U)) :
    frame (fermionLinks U) (external u (fermionLinks U)) (Tree.response β hc v w x α U) =
      vacuum (fermionLinks U) * probe u (Tree.response β hc v w x α U) := by
  rw [Tree.response,Adapter.mix hb hc x α hr,Adapter.match_row]
  exact undivided_row hr u _ _ _ _ _ _ _

end Signed

end ChargeLimit.Thermal
