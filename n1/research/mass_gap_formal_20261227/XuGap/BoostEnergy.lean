import XuGap.AdaptedBoost
import XuGap.RealCutoff

/-!
# The boosted energy band, including the scaled units of C.1
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}

theorem split_square (k : Momentum) :
    ‖k‖^2 = (k 0)^2 + ‖(splitPosition k).2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs,sq_abs]
  rfl

variable (B : AdaptedBoost A E)

theorem AdaptedBoost.spatial (k : Momentum) :
    ‖(splitPosition (B.axes k)).2‖ = ‖(splitPosition k).2‖ := by
  have h := split_square (B.axes k)
  rw [B.axes.norm_map,B.time,split_square] at h
  nlinarith [norm_nonneg (splitPosition (B.axes k)).2,norm_nonneg (splitPosition k).2]

theorem AdaptedBoost.energy (he : 0 < E) (hh : E ≤ 1) :
    EnergyLipschitz (A.momentum B.g) (1/E) := by
  intro p hp
  let k := B.axes (jointVector p)
  have h : |k 3| ≤ p.1 := by
    have hl := PiLp.norm_apply_le (splitPosition k).2 2
    rw [show ‖(splitPosition k).2‖ = ‖p.2‖ by rw [B.spatial,split_joint]] at hl
    exact hl.trans hp
  have ht : k 0 = p.1 := B.time _
  have hm := B.map (jointVector p)
  rw [split_joint] at hm
  rw [hm]
  change boostTime E k ≤ _
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (boost_coeff he hh).1
  rw [boostTime,ht,div_eq_mul_one_div (p.1 + k 3) E]
  linarith

theorem AdaptedBoost.cut (he : 0 < E) (hh : E ≤ 1) (d : ℝ) (v : H) :
    S.cut d ((A.motion B.g).W (S.cut (E*d) v)) =
      (A.motion B.g).W (S.cut (E*d) v) := by
  have h := A.energy_image B.g (e := E*d) (B.energy he hh) (by positivity) v
  rwa [← mul_assoc,one_div,inv_mul_cancel₀ he.ne',one_mul] at h

theorem AdaptedBoost.input (he : 0 < E) (hh : E ≤ 1) (d : ℝ) (v : H) :
    (S.input d).includeBand ((A.motion B.g).W (S.cut (E*d) v)) =
      A.transform B.g ((S.input (E*d)).includeBand v) :=
  Subtype.ext (B.cut he hh d v)

#print axioms XuGap.split_square
#print axioms XuGap.AdaptedBoost.spatial
#print axioms XuGap.AdaptedBoost.energy
#print axioms XuGap.AdaptedBoost.cut
#print axioms XuGap.AdaptedBoost.input

end XuGap
