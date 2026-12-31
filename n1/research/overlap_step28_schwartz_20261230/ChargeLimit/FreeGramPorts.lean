import ChargeLimit.FreeGramEntries

/-! Each of the two rows has precisely six active labels. The scalar comparison uses only 36 pairs. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

def step (i α : Fin 4) : Fin 4 :=
  if i = 0 ∨ i = 1 then mate α else ![2,3,0,1] α

def route (d : Cube.Pair) (α : Fin 4) := step d.val.2 (step d.val.1 α)

lemma single_gamma (i α β : Fin 4) :
    ‖gamma i α β‖ = if β = step i α then 1 else 0 := by
  fin_cases i <;> fin_cases α <;> fin_cases β <;> simp [gamma,step,mate]

lemma single_blade (d : Cube.Pair) (α β : Fin 4) :
    ‖blade d α β‖ = if β = route d α then 1 else 0 := by
  rw [blade,Matrix.mul_apply,Finset.sum_eq_single (step d.val.1 α)]
  · simp [single_gamma,route]
  · intro j _ hj
    have h : gamma d.val.1 α j = 0 := norm_eq_zero.mp ((single_gamma _ _ _).trans (if_neg hj))
    rw [h,zero_mul]
  simp

def port (α : Fin 4) (d : Cube.Pair) : Cube.Input := (d,route d α)

lemma active_word (a : Cube.Input) (α : Fin 4) :
    word (unitSpin α) a ≠ 0 ↔ a = port α a.1 := by
  rw [word_unit,mul_ne_zero_iff,← norm_ne_zero_iff (a:=blade a.1 α a.2),single_blade]
  simp [port,Prod.ext_iff]

theorem active_iff (α : Fin 4) (a b : Cube.Input) :
    Active α a b ↔ a = port (mate α) a.1 ∧ b = port α b.1 := by
  have hp : parity α ≠ 0 := norm_ne_zero_iff.mp ((parity_norm α).trans_ne one_ne_zero)
  rw [Active,mirror_unit,mul_ne_zero_iff,mul_ne_zero_iff,active_word,active_word,
    and_iff_right hp]

theorem reads_iff {ι : Type} (l : Filter ι) (α : Fin 4) (A : ι → Table) (B : Table) :
    Reads l α A B ↔ ∀ d e, Tendsto
      (fun i => A i (port (mate α) d) (port α e)) l (𝓝 (B (port (mate α) d) (port α e))) := by
  constructor
  · exact fun h d e => h _ _ ((active_iff _ _ _).mpr ⟨rfl,rfl⟩)
  intro h a b hab
  obtain ⟨ha,hb⟩ := (active_iff _ _ _).mp hab
  rw [ha,hb]
  exact h _ _

end ChargeLimit.FreeGram
