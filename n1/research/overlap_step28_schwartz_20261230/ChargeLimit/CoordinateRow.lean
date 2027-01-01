import ChargeLimit.StationLocal
import ChargeLimit.PlaquetteReverse

/-! SU(2) on the identity hemisphere is determined by three real entries of its first row. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open scoped ComplexConjugate

def hemisphere (g : SU2) := 0 < (g.val 0 0).re

lemma pair (g : SU2) : g.val 1 1 = conj (g.val 0 0) ∧ g.val 1 0 = -conj (g.val 0 1) := by
  have he : star g.val = g.val.adjugate := Finite.inverse_adjugate g
  rw [Matrix.adjugate_fin_two] at he
  have h1 := congrArg (fun A : Mat => A 0 0) he
  have h2 := congrArg (fun A : Mat => A 1 0) he
  simp [Matrix.star_apply] at h1 h2
  exact ⟨h1.symm,by rw [h2,neg_neg]⟩

lemma sphere (g : SU2) :
    (g.val 0 0).re ^ 2 + (g.val 0 0).im ^ 2 + Complex.normSq (g.val 0 1) = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have he := congrArg (fun A : Mat => A 0 0) hu
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,
    Matrix.one_apply,if_pos] at he
  change g.val 0 0 * conj (g.val 0 0) + g.val 0 1 * conj (g.val 0 1) = 1 at he
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.ofReal_eq_one] at he
  rw [Complex.normSq_apply (g.val 0 0)] at he
  simpa only [pow_two] using he

theorem recover (hg : hemisphere g) (hh : hemisphere h)
    (ha : (g.val 0 0).im = (h.val 0 0).im) (hb : g.val 0 1 = h.val 0 1) : g = h := by
  have h0 := sphere g
  rw [ha,hb] at h0
  have e : (g.val 0 0).re = (h.val 0 0).re := by
    unfold hemisphere at hg hh
    nlinarith [sphere h]
  have ea := Complex.ext e ha
  apply Subtype.ext
  ext i j : 2
  fin_cases i <;> fin_cases j
  · exact ea
  · exact hb
  · exact (pair g).2.trans ((congrArg (fun z => -conj z) hb).trans (pair h).2.symm)
  exact (pair g).1.trans ((congrArg (fun z => conj z) ea).trans (pair h).1.symm)

end Coordinates

end ChargeLimit.Chart
