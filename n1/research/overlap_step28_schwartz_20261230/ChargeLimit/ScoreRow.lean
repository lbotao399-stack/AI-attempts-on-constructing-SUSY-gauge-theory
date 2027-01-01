import ChargeLimit.ScoreWard
import ChargeLimit.AdapterFitted

/-! The complete one-letter tree derivative with the link form retained as an explicit correction. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def gaugeRead (β : ℝ) (A : Links N) (x : Sites N) (α : Fin 4) :=
  Adapter.row x α (fun i a => factor K β * symmetricForce (A a) i x)

theorem Tangent.schedule (h : Tangent u D) (hd : Aligned D A) (hb : β ≠ 0)
    (φ : Grassmann N →ₗ[ℂ] ℂ) (x : Sites N) (α : Fin 4) :
    HasDerivAt (fun t => φ (Adapter.schedule β K.valid x α (u t)))
      (φ (gaugeRead K β A x α)) 0 := by
  simp only [Adapter.match_row,gaugeRead,Adapter.row,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ =>
    (h.ward K hd hb x i a).ofReal_comp.mul_const _

def response (β : ℝ) (hc : IsCutoff c) (v w : ℂ) (x : Sites N)
    (α : Fin 4) (U : GaugeField (N*2)) :=
  (4/(β:ℂ)) • (Equation.response v w β hc x α U - v • Adapter.correction x α U)

def symbol (β : ℝ) (v w : ℂ) (A : Links N) (x : Sites N) (α : Fin 4) :=
  (2*v) • gaugeRead K β A x α +
    (-w) • Adapter.spin (field A x) (Center.operator 1) x α

theorem equations (k : Tangent U A) (hf : Feasible U u) (hb : β ≠ 0) (hz : 0 < factor K β)
    (hm : HasRate β c u (factor K β * (effective A / 4)))
    (v w : ℂ) (φ : Grassmann N →ₗ[ℂ] ℂ) (x : Sites N) (α : Fin 4) :
    HasDerivAt (fun t => φ (response β K.valid v w x α (u t)))
      (φ (symbol K β v w A x α)) 0 := by
  obtain ⟨D,h,_⟩ := smooth_iff.mp hf.1
  have hd := (h.weighted_optimal K k hf.2 hb hz).mp hm
  have he := ((h.schedule K hd hb φ x α).const_mul (2*v)).add
    ((h.spin_mark K.valid φ x α).const_mul (-w))
  rw [measured_eq hd] at he
  simp only [symbol,map_add,map_smul,smul_eq_mul]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [h.regular K.valid] with t ht
  simp only [response,Adapter.mix hb _ _ _ ht,map_add,map_smul,smul_eq_mul,Pi.add_apply]

end ChargeLimit.Tree
