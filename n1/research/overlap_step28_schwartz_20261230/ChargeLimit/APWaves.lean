import ChargeLimit.APTone
import ChargeLimit.APDye
import ChargeLimit.APField

/-! Complex amplitudes of the real waves, with coincident transfers kept. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

def shape (cut : Lattice N) (i : Fin 4) (s : Bool) : Sites N :=
  if s then sinSite cut i else cosSite cut i

def weight (s : Bool) : ℂ := if s then -Complex.I/2 else 1/2

def amp (s : Bool) (i : Fin 4) (p q : Lattice N) : ℂ :=
  (if p = q + unitStep i then weight s else 0) +
  (if p = q - unitStep i then star (weight s) else 0)

lemma split (s : Bool) (cut : Lattice N) (i : Fin 4) (x : Lattice N) :
    (shape cut i s x : ℂ) =
      weight s * tone cut i x + star (weight s) * star (tone cut i x) := by
  cases s <;> apply Complex.ext <;>
    norm_num [shape,cosSite,sinSite,weight,div_eq_mul_inv,Complex.star_def,
      Complex.mul_re,Complex.mul_im] <;> ring

lemma slice_first (s : Bool) (cut : Lattice N) (i : Fin 4) (p q : Lattice N) :
    slice cut (first (shape cut i s)) p q = amp s i p q • prod 1 L := by
  have hu := dye_shift (cut:=cut) (τ:=fun q => q + unitStep i) L
    (fun q x => tone_up cut q x i) p q
  have hd := dye_shift (cut:=cut) (τ:=fun q => q - unitStep i) L
    (fun q x => tone_down cut q x i) p q
  simp only [first,split]
  rw [dye_add,dye_smul,dye_smul,s_add,s_smul,s_smul,hu,hd,amp,add_smul]
  split_ifs <;> simp

end ChargeLimit.Screening
