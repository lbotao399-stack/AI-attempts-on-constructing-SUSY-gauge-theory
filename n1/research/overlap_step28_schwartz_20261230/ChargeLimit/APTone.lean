import ChargeLimit.APTransfer

/-! The two real profiles are the real and imaginary parts of a single periodic wave. -/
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
open Dispersion (wave)

def tone (cut : Lattice N) (i : Fin 4) (x : Lattice N) : ℂ :=
  rootOf N ^ (x i - cut i - 1).val

def cosSite (cut : Lattice N) (i : Fin 4) : Sites N := fun x => (tone cut i x).re
def sinSite (cut : Lattice N) (i : Fin 4) : Sites N := fun x => (tone cut i x).im

lemma root_unit (N : ℕ+) : star (rootOf N) * rootOf N = 1 := by
  rw [rootOf,phaseOf,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  simp

lemma tone_unit (cut : Lattice N) (i : Fin 4) (x : Lattice N) :
    star (tone cut i x) * tone cut i x = 1 := by
  rw [tone,star_pow,← mul_pow,root_unit,one_pow]

lemma squares (cut : Lattice N) (i : Fin 4) (x : Lattice N) :
    cosSite cut i x ^ 2 + sinSite cut i x ^ 2 = 1 := by
  have he := congrArg Complex.re (tone_unit cut i x)
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.one_re] at he
  rw [cosSite,sinSite]
  nlinarith

lemma tone_up (cut q x : Lattice N) (i : Fin 4) :
    tone cut i x * wave cut (frequency q) x =
      wave cut (frequency (q + unitStep i)) x := by
  rw [mul_comm,tone,wave,wave]
  simp only [raise,mul_pow,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma tone_down (cut q x : Lattice N) (i : Fin 4) :
    star (tone cut i x) * wave cut (frequency q) x =
      wave cut (frequency (q - unitStep i)) x := by
  have he := tone_up cut (q - unitStep i) x i
  rw [sub_add_cancel] at he
  rw [← he,← mul_assoc,tone_unit,one_mul]

end ChargeLimit.Screening
