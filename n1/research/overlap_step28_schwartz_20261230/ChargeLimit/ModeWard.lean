import ChargeLimit.ModeExtract
import ChargeLimit.ModeFixture

/-! Tree-level identification in both centered channels on the same finite product test. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

open Tree (Links field factor symmetricForce)
variable {f : SU2 → ℝ} (K : Force.Collar f) {β : ℝ}

def link (β : ℝ) (A : Links N) (x : Lattice N) (a : Fin 3) : Covector :=
  forceVector (fun i d => factor K β * symmetricForce (A d) i x) a

def output (β : ℝ) (z : Phase) (c : Bool) (t v w : ℂ)
    (A : Links N) (x : Lattice N) (a : Fin 3) : Spin :=
  (2*v) • reading c t Channel.gauge z (color (field A x) a) (link K β A x a) +
    (-w) • reading c t Channel.fermion z (color (field A x) a) (link K β A x a)

lemma Anti.symbol_record (h : Anti N z) (β : ℝ) (v w : ℂ)
    (A : Links N) (x : Lattice N) (a : Fin 3) :
    record z x a (Tree.symbol K β v w A x) =
      (2*v) • Channel.slash (link K β A x a) +
        (-w) • (gammaForm (color (field A x) a) * symbol z) := by
  ext s b
  simp only [record,Matrix.of_apply,Tree.symbol,Tree.gaugeRead,map_add,map_smul,
    smul_eq_mul,h.spin,h.force,link,Matrix.add_apply,Matrix.smul_apply]

theorem Anti.project (h : Anti N z) (β : ℝ) (c : Bool) {t : ℂ} (ht : t ≠ 0) (v w : ℂ)
    (A : Links N) (x : Lattice N) (a : Fin 3) :
    proj c * record z x a (Tree.symbol K β v w A x) * proj (!c) =
      output K β z c t v w A x a := by
  rw [h.symbol_record K,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,gauge_reading c ht (alternating A x a) z,
    spin_reading c ht (alternating A x a),output]

end ChargeLimit.Dispersion
