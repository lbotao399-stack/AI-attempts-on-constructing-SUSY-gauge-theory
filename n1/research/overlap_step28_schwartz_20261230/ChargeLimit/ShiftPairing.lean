import ChargeLimit.WordEnergy

/-! Polarization at a positive intermediate heat. It uses all
finite sums, with no regularity on individual representatives. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

namespace ShiftLaw
variable (w : ShiftLaw G S)

def translated (w : ShiftLaw G S) (ht : 0 < t) (a : Three) : Entries D where
  toFun x := G (S t (-a) x)
  map_add' x y := by
    ext b
    rw [LinearMap.add_apply,← w.reflect _ ht,← w.reflect _ ht,← w.reflect _ ht,map_add,
      LinearMap.add_apply]
  map_smul' c x := by
    ext b
    rw [LinearMap.smul_apply,← w.reflect _ ht,← w.reflect _ ht,map_smulₛₗ,
      LinearMap.smul_apply]

lemma translated_apply (ht : 0 < t) (a : Three) (x y : D) :
    w.translated ht a x y = G x (S t a y) := (w.reflect t ht a x y).symm

include w in
lemma swapped (hg : Gram G) (ht : 0 < t) (a : Three) (x y : D) :
    G y (S t a x) = star (G x (S t (-a) y)) := by rw [hg.adjoint,w.reflect _ ht]

end ShiftLaw

namespace Polar
variable (B : Entries D) (x y : D)

lemma plus (c : ℂ) : B (x+c • y) (x+c • y) =
    B x x + c * B x y + star c * B y x + star c * c * B y y := by
  simp only [map_add,map_smulₛₗ,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,starRingEnd_apply,RingHom.id_apply]
  ring

lemma minus (c : ℂ) : B (x-c • y) (x-c • y) =
    B x x - c * B x y - star c * B y x + star c * c * B y y := by
  rw [sub_eq_add_neg,← neg_smul,plus,star_neg]
  ring

lemma difference (c : ℂ) : B (x+c • y) (x+c • y) - B (x-c • y) (x-c • y) =
    2 * (c * B x y + star c * B y x) := by rw [plus,minus]; ring

lemma sum (c : ℂ) (hc : ‖c‖ = 1) :
    B (x+c • y) (x+c • y) + B (x-c • y) (x-c • y) = 2 * (B x x + B y y) := by
  rw [plus,minus,star_def,conj_mul',hc,ofReal_one]
  ring

lemma mixed : B x y =
    ((B (x+y) (x+y) - B (x-y) (x-y)) -
    I * (B (x+I • y) (x+I • y) - B (x-I • y) (x-I • y))) / 4 := by
  have he := difference B x y 1
  rw [one_smul,star_one] at he
  rw [he,difference,star_def,conj_I]
  linear_combination (B x y - B y x) / 2 * I_mul_I

end Polar
end ChargeLimit.Heat
