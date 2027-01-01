import ChargeLimit.GXLocal
import ChargeLimit.GXCharacter

/-! Exact Fourier projection of a single two-wave local kernel including its genuine uniform mixed derivative. -/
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
variable {f : ℂ → ℂ → ℂ}

def coeff (p q a : Lattice N) : ℂ :=
  (N.val:ℂ)⁻¹ ^ 4 * (star (signal (momentum p) a) * signal (momentum q) a)

lemma coeff_sum (p q : Lattice N) : ∑ a, coeff p q a = if p = q then 1 else 0 := by
  have hn : (N.val:ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  simp only [coeff,← Finset.mul_sum,signal_orthogonal]
  split <;> simp [hn]

lemma wave_neg (N : ℕ+) (j : Fin 4) (d : ℤ) : wave N j (-d) = -wave N j d := by
  simp [wave]

lemma coeff_shift (p q a : Lattice N) (j : Fin 4) (d : ℤ) :
    coeff p q a * signal (wave N j d) a = coeff p (translate N j d q) a := by
  rw [coeff,coeff,← signal_step]
  ring

def extract (p q : Lattice N) (j : Fin 4) (d : ℤ) (f : ℂ → ℂ → ℂ) (x y : ℝ) :=
  ∑ a, coeff p q a * f (y * signal (wave N j d) a) (x * signal (-wave N j d) a)

theorem project (h : Local f) (p q : Lattice N) (j : Fin 4) (d : ℤ) :
    Data2 (extract p q j d f)
      (if p = q then f 0 0 else 0)
      (if p = translate N j (-d) q then minus f else 0)
      (if p = translate N j d q then pos f 0 else 0)
      (if p = q then both f else 0) := by
  have hp (a : Lattice N) := (Data2.const (coeff p q a)).times
    (h.modulated _ _ (signal_neg (wave N j d) a))
  have hh := Data2.total hp
  have hs (a : Lattice N) (b : ℂ) (s : ℤ) : coeff p q a * (b * signal (wave N j s) a) =
      coeff p (translate N j s q) a * b := by rw [← coeff_shift]; ring
  simp only [zero_mul,zero_add,← wave_neg N j d,hs,← Finset.sum_mul,
    coeff_sum,ite_mul,one_mul] at hh
  simpa only [wave_neg] using! hh

end ChargeLimit.VectorLoop.FiniteDet
