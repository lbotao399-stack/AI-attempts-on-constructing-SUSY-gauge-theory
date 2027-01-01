import ReadingFit.Letters

/-! The kernel is stable for a joint list. On a single component the usual diagonal character is recovered only after the lower readings vanish. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def rho : Module.End ℂ ArrayRow :=
  LinearMap.pi fun l => phase l • (LinearMap.proj l)

theorem rho_at (x : ArrayRow) (l : Word) : rho x l = phase l * x l := rfl

theorem rho_four (x : ArrayRow) : rho (rho (rho (rho x))) = x := by
  funext l
  simp only [rho_at]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,
    show phase l * phase l * phase l * phase l = 1 by simpa [pow_succ] using phase_four l,one_mul]

variable {P : Symbol}

theorem AtOrigin.rotate_list (h : AtOrigin P) {t : Word → Prop} (d : Down t)
    {x : ArrayRow} (v : ∀ l, t l → tensor P x l = 0) :
    ∀ l, t l → tensor P (rho x) l = 0 := by
  apply (h.list_iff d (rho x)).mpr
  intro l e
  rw [rho_at,(h.list_iff d x).mp v l e,mul_zero]

theorem AtOrigin.top (h : AtOrigin P) {x : ArrayRow} {l : Word} (v : Below l (tensor P x)) :
    tensor P (rho x) l = phase l * tensor P x l := by
  have a := (h.below l x).mp v
  have b : Below l (rho x) := by
    intro j k m
    rw [rho_at,a j k m,mul_zero]
  rw [h.evaluation b,rho_at,h.evaluation a]

def induced (P : Symbol) : Module.End ℂ ArrayRow :=
  (tensor P).comp (rho.comp (solve weight (tensor P)))

theorem AtOrigin.change (h : AtOrigin P) (x : ArrayRow) :
    induced P (tensor P x) = tensor P (rho x) := by
  rw [induced, LinearMap.comp_apply, LinearMap.comp_apply, h.all_slots.back]

end ReadingFit

#print axioms ReadingFit.rho_at
#print axioms ReadingFit.rho_four
#print axioms ReadingFit.AtOrigin.rotate_list
#print axioms ReadingFit.AtOrigin.top
#print axioms ReadingFit.AtOrigin.change
