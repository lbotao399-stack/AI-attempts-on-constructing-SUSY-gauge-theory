import ChargeLimit.ScoreAverage
import ChargeLimit.AdapterWitness
import ChargeLimit.LeafOptimal

/-! The symmetric logarithmic derivative at the actual Wilson law, with the positive sign of the original site force. -/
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

open Whitney (edgeNorm lapEdges)

theorem Tangent.ward (h : Tangent u D) (hd : Aligned D A) (hb : β ≠ 0)
    (x : Sites N) (i : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.ward β (wilsonFamily N β K.valid) x i a (u t))
      (factor K β * symmetricForce (A a) i x) 0 := by
  have he := ((h.force K hd hb false (Equation.coarse false x i) a).add
    (h.force K hd hb true (Equation.coarse true x i) a)).div_const 2
  have hh (t : ℝ) :
      Adapter.ward β (wilsonFamily N β K.valid) x i a (u t) =
        (responseLink K β false (Equation.coarse false x i) a (u t) +
          responseLink K β true (Equation.coarse true x i) a (u t)) / 2 := by
    unfold Adapter.ward responseLink
    ring
  simp_rw [hh]
  apply he.congr_deriv
  simp only [symmetricForce,average,Equation.coarse,Bool.false_eq_true,↓reduceIte]
  ring

theorem Tangent.literal (h : Tangent u D) (hd : Aligned D A) (hb : β ≠ 0)
    (x : Sites N) (i : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.literal β (wilsonFamily N β K.valid) x i a (u t))
      (2 * (factor K β * symmetricForce (A a) i x)) 0 := by
  simp_rw [Adapter.coefficient]
  exact (h.ward K hd hb x i a).const_mul 2

def forceReading (β : ℝ) (hc : IsCutoff c) (u : ℝ → GaugeField (N*2)) (a : Fin 3) : Edges N :=
  fun i x => _root_.deriv (fun t => Adapter.literal β (wilsonFamily N β hc) x i a (u t)) 0

theorem actual_force (k : Tangent U A) (hf : Feasible U u) (hb : β ≠ 0) (hz : 0 < factor K β)
    (hm : HasRate β c u (factor K β * (effective A / 4))) (a : Fin 3) :
    forceReading β K.valid u a = (2 * factor K β) • symmetricForce (A a) := by
  obtain ⟨D,h,_⟩ := smooth_iff.mp hf.1
  have hd := (h.weighted_optimal K k hf.2 hb hz).mp hm
  funext i x
  rw [forceReading,(h.literal K hd hb x i a).deriv,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,mul_assoc]

theorem bound (k : Tangent U A) (hf : Feasible U u) (hb : β ≠ 0) (hz : 0 < factor K β)
    (hm : HasRate β c u (factor K β * (effective A / 4))) (a : Fin 3) :
    edgeNorm (forceReading β K.valid u a - (2 * factor K β) • stencil (A a)) ≤
      1048640 * factor K β * edgeNorm (lapEdges (lapEdges (A a))) := by
  rw [actual_force K k hf hb hz hm,← smul_sub,edge_scale,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (table (A a)) (by positivity :
    0 ≤ 2 * factor K β)).trans_eq (by ring)

end ChargeLimit.Tree
