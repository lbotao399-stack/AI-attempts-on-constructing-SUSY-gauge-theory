import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! True four-dimensional elementary plaquette curl quadratic form.
One color; all three physical colors sum without an extra factor. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open scoped BigOperators ComplexConjugate

def curlEntry (d v:Fin 4→ℂ) (a b:Fin 4) : ℂ := d a*v b-d b*v a

def sixCurl (d v:Fin 4→ℂ) : ℝ :=
  Complex.normSq (curlEntry d v 0 1)+
  Complex.normSq (curlEntry d v 0 2)+
  Complex.normSq (curlEntry d v 0 3)+
  Complex.normSq (curlEntry d v 1 2)+
  Complex.normSq (curlEntry d v 1 3)+
  Complex.normSq (curlEntry d v 2 3)

def sqLength (v:Fin 4→ℂ) : ℝ := ∑ a,Complex.normSq (v a)
def hermitianPair (d v:Fin 4→ℂ) : ℂ := ∑ a,conj (d a)*v a

theorem actual_six_curl_gram (d v:Fin 4→ℂ) :
    sixCurl d v=sqLength d*sqLength v-Complex.normSq (hermitianPair d v) := by
  simp only [sixCurl,curlEntry,sqLength,hermitianPair,Fin.sum_univ_four,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

theorem curl_gradient (d:Fin 4→ℂ) (a b:Fin 4)(s:ℂ):
    curlEntry d (fun i=>d i*s) a b=0 := by
  simp [curlEntry]
  ring

theorem actual_transverse_energy (d v:Fin 4→ℂ)
    (h:hermitianPair d v=0) :
    sixCurl d v=sqLength d*sqLength v := by
  rw [actual_six_curl_gram,h,Complex.normSq_zero,sub_zero]

end B7ActualDoubledQuadratic
