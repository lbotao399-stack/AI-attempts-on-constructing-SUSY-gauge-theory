import ChargeLimit.IntegratedAverage
import ChargeLimit.ConditionalSpin
import ChargeLimit.ScoreRow

/-! Joint response of the actual Grassmann rows, including the quadratic subtraction at its exact location. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable (x : Lattice N) (α : Fin 4) (φ : Grassmann N →ₗ[ℂ] ℂ)

def gauge (A : Tree.Links N) (x : Lattice N) (α : Fin 4) :=
  Adapter.row x α (fun i a => Tree.symmetricForce (A a) i x)

def symbol (v w : ℂ) (A : Tree.Links N) (x : Lattice N) (α : Fin 4) :=
  (2*v) • gauge A x α + (-w) • Adapter.spin (Tree.field A x) (Center.operator 1) x α

theorem schedule (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun β U => φ (Adapter.schedule β hc x α U)) (φ (gauge A x α)) := by
  have h (i : Fin 4) (a : Fin 3) := Reads.real
    (v:=fun β => Adapter.ward β (wilsonFamily N β hc) x i a)
    (fun β _ => ward_cont x i a hc β) (ward x i a hc hP k)
  simp only [Adapter.match_row,gauge,Adapter.row,map_sum,map_smul,smul_eq_mul]
  exact Reads.sum fun i => Reads.sum fun a => (h i a).mul_const _

theorem equations (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (v w : ℂ) :
    Reads c P (fun β U => φ (Tree.response β hc v w x α U)) (φ (symbol v w A x α)) := by
  simp only [symbol,map_add,map_smul,smul_eq_mul]
  apply (((schedule x α φ hc hP k).const_mul (2*v)).add
    ((spin_read x α φ hc hP k).const_mul (-w))).congr
  intro β hb U hn
  have hr := (wilsonFamily N β hc).regular U hn
  simp only [Tree.response,Adapter.mix hb.ne' hc x α hr,map_add,map_smul,smul_eq_mul]

end Model

end ChargeLimit.Thermal
