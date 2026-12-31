import ChargeLimit.ContactHierarchy
import ChargeLimit.ContactPair

/-! Two upper spin components in a fixed oriented plaquette. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

variable {c : SU2 → ℝ}

def doublet (i k : Fin 4) : Fin 2 → Paper.Field :=
  ![.strength i k 0, .strength i k 1]

lemma identity_row (l : Paper.Field) : EigenRow 1 l := by
  intro m hm
  by_cases h : l = m
  · rw [h]
  exact absurd (Matrix.one_apply_ne h) hm

lemma doublet_charge (i k : Fin 4) :
    (∏ j, phase (doublet i k j)) ≠ 1 := by
  norm_num [doublet,Fin.prod_univ_two,phase,Complex.I_mul_I]

theorem doublet_zero (hw : IndexWindow N c) (β : ℝ) (i k : Fin 4)
    {x : Fin 2 → Lattice N} (hx : Function.Injective x) :
    expectation β c (letters 1 (doublet i k) x) = 0 := by
  rw [expectation,(hw.axial β).zero (fun _ => identity_row _) (doublet_charge i k) hx,zero_div]

theorem completed_zero (hw : IndexWindow N c) (a β : ℝ) (i k : Fin 4)
    (f : Ordered.Points 2 → ℂ) :
    hierarchy N a β c 1 (doublet i k) f = 0 :=
  selection hw a β (fun _ => identity_row _) (doublet_charge i k) f

lemma identity_mixed (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Finite.mixed 1 x U l = latticeField x U l := by
  simp [Finite.mixed,Matrix.one_apply,ite_smul]

lemma doublet_repeated (i k : Fin 4) (x : Lattice N) :
    letters 1 (doublet i k) (fun _ => x) = localPair x i k := by
  funext U
  simp [letters,List.ofFn_succ,identity_mixed,doublet,localPair]

lemma injective_or_constant {α : Type} (x : Fin 2 → α)
    (h : x ∉ Set.range (fun y : α => (fun _ : Fin 2 => y))) : Function.Injective x := by
  have e : x 0 ≠ x 1 := by
    intro he
    apply h
    refine ⟨x 0,?_⟩
    funext i
    fin_cases i
    · rfl
    exact he
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij e
  · exact absurd hij.symm e
  · rfl

end ChargeLimit.Contact
