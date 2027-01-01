import ChargeLimit.GDPeriodic
import ChargeLimit.FermiPairs

/-! Periodic site waves, the external transfer, and the exact shift between integer and half-integer Fourier grids. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Screening (mesh mesh_pos)
open Propagator (label)
variable {N : ℕ+} {q : Lattice N} {d : ℤ}
variable {p k' : Lattice N} {x y : ℂ}

def signal (u : Space) (a : Lattice N) :=
  Dispersion.wave (opposite N) (z 1 u) a

lemma signal_add (u v : Space) (a : Lattice N) :
    signal (u+v) a = signal u a * signal v a := by
  have he (i : Fin 4) : z 1 (u+v) i = z 1 u i * z 1 v i := by
    simp only [z,one_smul]
    exact Screening.phase_add _ _
  simp only [signal,Dispersion.wave,he,mul_pow,Finset.prod_mul_distrib]

lemma signal_unit (u : Space) (a : Lattice N) :
    star (signal u a) * signal u a = 1 := by
  have hu : ∀ i, star (z 1 u i) * z 1 u i = 1 := Dispersion.phase_unitary _
  simp only [signal,Dispersion.wave,star_prod,star_pow,← Finset.prod_mul_distrib,← mul_pow,hu,
    one_pow,Finset.prod_const_one]

lemma signal_neg (u : Space) (a : Lattice N) :
    signal (-u) a * signal u a = 1 := by
  rw [← signal_add,neg_add_cancel]
  simp [signal,z,Dispersion.phase,Dispersion.wave]

lemma signal_step (q a : Lattice N) (j : Fin 4) (d : ℤ) :
    signal (momentum q) a * signal (wave N j d) a =
      signal (momentum (translate N j d q)) a := by
  rw [← signal_add,signal,signal,wrap]

lemma signal_origin (q a : Lattice N) :
    Dispersion.wave (opposite N) (Propagator.frequency q) a =
      signal (mesh N • corner) a * signal (momentum q) a := by
  have h : Propagator.frequency q = z 1 (mesh N • corner + momentum q) := by
    simp only [Propagator.frequency,z,one_smul]
    congr 1
    funext i
    change Propagator.momentum q i = mesh N * (1/2) + momentum q i
    rw [Propagator.momentum_eq,component,mesh,Propagator.level]
    ring
  rw [h,← signal_add]
  rfl

lemma signal_orthogonal (p q : Lattice N) :
    (∑ a : Lattice N, star (signal (momentum p) a) * signal (momentum q) a) =
      if p = q then (N.val:ℂ)^4 else 0 := by
  rw [← Propagator.orthogonal (opposite N) p q,Propagator.pairing]
  apply Finset.sum_congr rfl
  intro a _
  rw [signal_origin,signal_origin,star_mul',mul_mul_mul_comm,signal_unit,one_mul]

end ChargeLimit.VectorLoop.FiniteDet
