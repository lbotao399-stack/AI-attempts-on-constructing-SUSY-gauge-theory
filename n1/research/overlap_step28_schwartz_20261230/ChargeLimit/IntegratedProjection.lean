import ChargeLimit.IntegratedRows
import ChargeLimit.ModeResponse

/-! The two channels on each actual antiperiodic probe, after conditional Haar integration. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Projection
open Dispersion
open Cube (proj)
open Tree (field symmetricForce)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {z : Dispersion.Phase}

def link (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :=
  forceVector (fun i d => symmetricForce (A d) i x) a

def output (z : Dispersion.Phase) (b : Bool) (t v w : ℂ)
    (A : Tree.Links N) (x : Lattice N) (a : Fin 3) : Spin :=
  (2*v) • reading b t Channel.gauge z (color (field A x) a) (link A x a) +
    (-w) • reading b t Channel.fermion z (color (field A x) a) (link A x a)

lemma record_eq (h : Anti N z) (v w : ℂ) (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    record z x a (Model.symbol v w A x) =
      (2*v) • Channel.slash (link A x a) +
        (-w) • (Channel.gammaForm (color (field A x) a) * Dispersion.symbol z) := by
  ext s b
  simp only [record,Matrix.of_apply,Model.symbol,Model.gauge,map_add,map_smul,
    smul_eq_mul,h.spin,h.force,link,Matrix.add_apply,Matrix.smul_apply]

theorem project (h : Anti N z) (b : Bool) {t : ℂ} (ht : t ≠ 0) (v w : ℂ)
    (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    proj b * record z x a (Model.symbol v w A x) * proj (!b) =
      output z b t v w A x a := by
  rw [record_eq h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,gauge_reading b ht (alternating A x a) z,
    spin_reading b ht (alternating A x a),output]

theorem equations (hc : IsCutoff c) (hP : Model.Smooth P) (k : Tree.Tangent P A)
    (l : Fin 4 → ℤ) (d : Bool) {t : ℂ} (ht : t ≠ 0) (v w : ℂ)
    (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    Model.Reads c P (fun β U => projected β hc (phase (angle N l)) d v w x a U s b)
      (output (phase (angle N l)) d t v w A x a s b) := by
  rw [← project (antiperiodic N l) d ht v w A x a]
  simp only [projected,Cube.proj,Matrix.mul_diagonal,Matrix.diagonal_mul,record,Matrix.of_apply]
  exact ((Model.equations x s (probe (test (phase (angle N l)) x a b)) hc hP k v w).const_mul _).mul_const _

end Projection

end ChargeLimit.Thermal
