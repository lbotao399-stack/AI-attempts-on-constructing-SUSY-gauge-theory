import XuGap.FinitePart

open Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace XuGap

/-- The conjugate-reflected extension of the ordinary scalar limit is
complex linear, despite each of its two conjugations being anti-linear. -/
def FinitePart.conjugateExtension (F : FinitePart) : FinitePart where
  value := {
    toFun := fun f => conj (F.value (fun t => conj (f t)))
    map_add' := by
      intro f g
      rw [show (fun t => conj ((f+g) t)) =
        (fun t => conj (f t)) + (fun t => conj (g t)) by
        funext t; simp]
      simp
    map_smul' := by
      intro c f
      rw [show (fun t => conj ((c • f) t)) =
        conj c • (fun t => conj (f t)) by
        funext t; simp [smul_eq_mul]]
      simp [smul_eq_mul] }
  limit := by
    intro f z h
    change conj (F.value (fun t => conj (f t))) = z
    have h' : Tendsto (fun t => conj (f t)) atTop (𝓝 (conj z)) :=
      (Complex.continuous_conj.tendsto z).comp h
    rw [F.limit h']
    simp

/-- A single real-compatible finite part on every scalar function at once. -/
def FinitePart.realExtension (F : FinitePart) : FinitePart where
  value := (1/2 : ℂ) • (F.value + F.conjugateExtension.value)
  limit := by
    intro f z h
    change (1/2 : ℂ) * (F.value f + F.conjugateExtension.value f) = z
    rw [F.limit h,F.conjugateExtension.limit h]
    ring

theorem FinitePart.realExtension_apply (F : FinitePart) (f : ℝ → ℂ) :
    F.realExtension.value f =
      (F.value f + conj (F.value (fun t => conj (f t)))) / 2 := by
  change (1/2 : ℂ) * (F.value f + conj (F.value (fun t => conj (f t)))) = _
  ring

theorem FinitePart.realExtension_conj (F : FinitePart) (f : ℝ → ℂ) :
    F.realExtension.value (fun t => conj (f t)) =
      conj (F.realExtension.value f) := by
  change (1/2:ℂ)*(F.value (fun t=>conj (f t)) +
    conj (F.value (fun t=>conj (conj (f t))))) =
    conj ((1/2:ℂ)*(F.value f+conj (F.value (fun t=>conj (f t)))))
  have hc : conj (1/2:ℂ) = (1/2:ℂ) := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.conj_ofReal]
  simp only [map_mul,map_add,Complex.conj_conj,hc]
  ring

/-- Existing assigned finite parts are unchanged if the roster already
satisfies the conjugation compatibility on the function in question. -/
theorem FinitePart.realExtension_preserves (F : FinitePart) (f : ℝ → ℂ)
    (h : F.value (fun t => conj (f t)) = conj (F.value f)) :
    F.realExtension.value f = F.value f := by
  rw [F.realExtension_apply,h]
  simp

#print axioms XuGap.FinitePart.conjugateExtension
#print axioms XuGap.FinitePart.realExtension
#print axioms XuGap.FinitePart.realExtension_apply
#print axioms XuGap.FinitePart.realExtension_conj
#print axioms XuGap.FinitePart.realExtension_preserves
end XuGap
