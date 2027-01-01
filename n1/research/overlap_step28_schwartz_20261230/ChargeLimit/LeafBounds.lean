import ChargeLimit.LeafOptimal
import ChargeLimit.LeafForward

/-! Second-order clover and first-order forward accuracy on every lift attaining the least full logarithmic coefficient. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def forwardError (u : ℝ → GaugeField (N*2)) (A : Links N)
    (a : Fin 3) (i j : Fin 4) (x : Sites N) :=
  ‖(-8:ℂ) * _root_.deriv (fun t => fieldStrength (u t) x i j a) 0 - (curl (A a) i j x:ℂ)‖

theorem forward_error (h : Tangent u D) (hd : Aligned D A) (a : Fin 3) (i j : Fin 4) :
    Whitney.size (forwardError u A a i j) ≤ 2048 * Whitney.roughness (curl (A a)) := by
  refine Eq.trans_le ?_ (Whitney.point_error (A a) i j)
  simp only [Whitney.size,Whitney.mass,forwardError,(h.raw _ _ _ _).deriv,forward,hd a,
    ← mul_assoc,Whitney.point,Pi.sub_apply,show (-8:ℂ) * (-1/2) = 4 by norm_num]
  simp only [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

theorem joint (k : Tangent U A) (hf : Feasible U u) (hb : β ≠ 0) (hz : 0 < factor K β)
    (hm : HasRate β c u (factor K β * (effective A / 4))) (a : Fin 3) (i j : Fin 4) :
    Whitney.size (discrepancy u U a i j) ≤ 2048 * Whitney.total (Whitney.lapFaces (curl (A a))) ∧
    Whitney.size (forwardError u A a i j) ≤ 2048 * Whitney.roughness (curl (A a)) := by
  obtain ⟨D,h,_⟩ := smooth_iff.mp hf.1
  have hd := (h.weighted_optimal K k hf.2 hb hz).mp hm
  exact ⟨quarter h k hd _ _ _,forward_error h hd _ _ _⟩

end ChargeLimit.Tree
