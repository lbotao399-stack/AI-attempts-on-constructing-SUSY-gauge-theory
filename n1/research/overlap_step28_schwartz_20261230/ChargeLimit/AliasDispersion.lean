import ChargeLimit.AliasWave
import ChargeLimit.APNormalization

/-! The exact coarse eigenvalue for either real part of the physical periodic wave. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}
open Screening (shape tone rootOf mesh wilsonCost)
variable {cut : Lattice N}

def frequency (N : ℕ+) := Screening.latticeSq (mesh N)

lemma root_sum (N : ℕ+) : rootOf N + star (rootOf N) = ((2-frequency N:ℝ):ℂ) := by
  rw [frequency,← Screening.root_sq,Complex.ofReal_sub,Complex.ofReal_ofNat,
    Complex.normSq_eq_conj_mul_self,map_sub,map_one,← Complex.star_def,sub_mul,
    mul_sub,Screening.root_unit]
  ring

lemma cos_rule (cut x : Lattice N) (j : Fin 4) :
    tone cut j (x+unitStep j) + tone cut j (x-unitStep j) =
      ((2-frequency N:ℝ):ℂ) * tone cut j x := by
  have h := Screening.tone_step cut (x-unitStep j) j j
  rw [if_pos rfl,sub_add_cancel] at h
  have he : star (rootOf N) * tone cut j x = tone cut j (x-unitStep j) := by
    rw [h,← mul_assoc,Screening.root_unit,one_mul]
  rw [← he,Screening.tone_step,if_pos rfl,← add_mul,root_sum]

lemma wave (n : 1 < N.val) (cut : Lattice N) (j : Fin 4) (a : Bool) :
    Wave j (frequency N) (shape cut j a) := by
  refine ⟨Screening.lattice_pos n,fun _ hd x => Screening.fixed cut x a hd,fun x => ?_⟩
  cases a
  · simpa using! congrArg Complex.re (cos_rule cut x j)
  · simpa using! congrArg Complex.im (cos_rule cut x j)

end ChargeLimit.AxialSchur
