import ChargeLimit.Periodic.Probe

/-! The preconditioned scalar is exactly one. The preconditioned vector at zero admits a uniformly bounded inverse. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

abbrev Aₛ (h : ℝ) := A p.N Sc h
abbrev Aᵥ (h : ℝ) := A p.N Pol h

def J (h : ℝ) := slot (Equiv.refl (Lattice p.N))
  (fun k => (denom 1 h (momentum k):ℂ) • vectorInv 1 h (momentum k))

lemma scalar_zero (h : ℝ) :
    p.G h 0 = slot (Equiv.refl _) (fun k => (denom 1 h (momentum k):ℂ) • (1:Mat Sc Sc)) := by
  rw [G,origin,RealWave.zero_pair,RealWave.scalar_re]
  have hv := (FiniteDet.ghost_ok p.N p.c p.i p.j h 1).value
  simp only [FiniteDet.flat,ghost_flat] at hv
  exact hv

lemma vector_zero (hh : 0 < h) :
    p.Q h 0 = slot (Equiv.refl _) (fun k => principal 1 h (momentum k)) := by
  rw [Q,origin,RealWave.zero_pair,RealWave.tensor_re]
  have hv := (FiniteDet.vector_ok p.N p.c p.i p.j hh.ne' 1).value
  simp only [FiniteDet.flat,vector_flat] at hv
  exact hv

lemma start_scalar (hh : 0 < h) : p.Aₛ h * p.G h 0 * p.Aₛ h = 1 := by
  rw [Aₛ,scalar_zero,flat_sandwich]
  convert FiniteDet.slot_one (M:=Lattice p.N) (I:=Sc) using 2
  funext k
  have hn : (denom 1 h (momentum k):ℂ) ≠ 0 := by
    exact_mod_cast (safe hh (momentum k)).pos.ne'
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul]

lemma start_vector (hh : 0 < h) : p.Aᵥ h * p.Q h 0 * p.Aᵥ h * p.J h = 1 := by
  rw [Aᵥ,vector_zero p hh,flat_sandwich,J,FiniteDet.slot_mul]
  convert FiniteDet.slot_one (M:=Lattice p.N) (I:=Pol) using 2
  · rfl
  funext k
  have hn : (denom 1 h (momentum k):ℂ) ≠ 0 := by
    exact_mod_cast (safe hh (momentum k)).pos.ne'
  rw [Equiv.refl_apply,Matrix.smul_mul,Matrix.mul_smul,vector_inverse (safe hh _),
    smul_smul,inv_mul_cancel₀ hn,one_smul]

lemma j_norm (hh : 0 < h) : ‖p.J h‖ ≤ 256 := by
  have hh' (k : Lattice p.N) (a b : Pol) :
      ‖((denom 1 h (momentum k):ℂ) • vectorInv 1 h (momentum k)) a b‖ ≤ 16 :=
    inv_price hh _ a b
  exact (slot_bound (Equiv.refl _) (by norm_num) hh').trans_eq (by norm_num [Pol])

end Probe

end ChargeLimit.VectorLoop.WindowBound
