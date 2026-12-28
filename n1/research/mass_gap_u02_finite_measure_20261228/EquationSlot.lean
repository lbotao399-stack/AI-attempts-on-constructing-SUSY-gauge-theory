import XuGap.PhysicalOrder

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Move an arbitrary chosen equation to the last slot
-/

open Equiv
variable (r : XuGap.ActualU1FiniteRegulator) {k : ℕ}
  (F : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) (a : Fin (k+2))

def slotMove {k : ℕ} (a : Fin (k+2)) := swap a (Fin.natAdd k (1:Fin 2))

def earlier : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨k,fun U j => F U (slotMove a (Fin.castAdd 2 j))⟩

def partner : SourceRow r :=
  fun U => F U (slotMove a (Fin.natAdd k (0:Fin 2)))

theorem earlier_domain (h : InDomain r ⟨k+2,F⟩) : InDomain r (earlier r F a) :=
  fun j => h (slotMove a (Fin.castAdd 2 j))

theorem partner_covered (h : InDomain r ⟨k+2,F⟩) : Covered r (partner r F a) :=
  h (slotMove a (Fin.natAdd k (0:Fin 2)))

theorem moved_rows (g : SourceRow r)
    (he : ∀ U, F U a = r.physicalEquationRow U (g U)) (U : r.gaugeConfig) :
    (insertEquation r (earlier r F a) (partner r F a) g).rows U =
      F U ∘ slotMove a := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [insertEquation,earlier,extendTest]
  · intro i
    fin_cases i
    · simp [insertEquation,earlier,partner,extendTest]
    · simp [insertEquation,earlier,extendTest,slotMove,he]

theorem recover_request (g : SourceRow r)
    (he : ∀ U, F U a = r.physicalEquationRow U (g U)) :
    (⟨k+2,F⟩ : XuGap.ActualU1FiniteSourceRequest r) =
      reorderSource r (insertEquation r (earlier r F a) (partner r F a) g) (slotMove a) := by
  unfold reorderSource
  congr 1
  funext U j
  simp only [moved_rows r F a g he,Function.comp_apply,slotMove]
  change F U j = F U (swap a (Fin.natAdd k (1:Fin 2)) (swap a (Fin.natAdd k (1:Fin 2)) j))
  rw [swap_apply_self]

theorem earlier_ne (j : Fin k) : slotMove a (Fin.castAdd 2 j) ≠ a := by
  have t : slotMove a (Fin.natAdd k (1:Fin 2)) = a := swap_apply_right _ _
  intro e
  have q := (slotMove a).injective (e.trans t.symm)
  have p := congrArg Fin.val q
  simp at p
  omega

theorem partner_ne : slotMove a (Fin.natAdd k (0:Fin 2)) ≠ a := by
  have t : slotMove a (Fin.natAdd k (1:Fin 2)) = a := swap_apply_right _ _
  intro e
  have q := (slotMove a).injective (e.trans t.symm)
  have p := congrArg Fin.val q
  simp at p

#print axioms XuGap.OriginalMeasure.earlier_domain
#print axioms XuGap.OriginalMeasure.partner_covered
#print axioms XuGap.OriginalMeasure.moved_rows
#print axioms XuGap.OriginalMeasure.recover_request
#print axioms XuGap.OriginalMeasure.earlier_ne
#print axioms XuGap.OriginalMeasure.partner_ne

end XuGap.OriginalMeasure
