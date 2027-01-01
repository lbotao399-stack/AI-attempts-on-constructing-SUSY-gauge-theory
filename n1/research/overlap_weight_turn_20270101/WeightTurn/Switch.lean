import WeightTurn.Release
import WeightTurn.Budget

/-! The estimate is required only on active lattices and only for pure input of the indicated weight. Entries on all other lattices may be arbitrary. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {J : Columns} {s : Region} {B : Label →ₗ[ℂ] Raw}

def Priced (tr : Trajectory) (s : Region) (J : Columns) : Prop :=
  ∀ d V, PureWeight d V →
    (∀ i N, s d i N → ∀ γ, J d V i N γ ∈ polyDim (d - 2 * γ.length)) ∧
    ∀ γ l, ∀ ε > 0, ∃ C : ℝ, ∀ i N, s d i N →
      ‖coeff l (J d V i N γ)‖ ≤
        C * tr.a N ^ (-ε - ((d:ℝ) - 2 * γ.length - wordWeight l) / 2)

open scoped Classical in
def switched (s : Region) (J : Columns) (B : Label →ₗ[ℂ] Raw) : Columns := fun d =>
  { toFun V i N := if s d i N then J d V i N else insertion B V
    map_add' V W := by funext i N; simp only [map_add,Pi.add_apply]; split <;> rfl
    map_smul' c V := by funext i N; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]; split <;> rfl }

open scoped Classical in
theorem switched_at (d : ℕ) (V : Label) (i N : ℕ) :
    switched s J B d V i N = if s d i N then J d V i N else insertion B V := rfl

theorem priced_switch (h : Priced tr s J) (b : Lift B) :
    IsRen tr (combine (switched s J B)) := by
  apply budget
  intro d V v
  have a := h d V v
  have c := isRen_fam (bare tr b) d V v.mem
  constructor
  · intro i N γ
    rw [switched_at]
    split
    · next e => exact a.1 i N e γ
    · exact c.1 i N γ
  intro γ l ε he
  obtain ⟨C,u⟩ := a.2 γ l ε he
  obtain ⟨D,w⟩ := c.2 γ l ε he
  refine ⟨max C D,fun i N => ?_⟩
  rw [switched_at]
  split
  · next e => exact (u i N e).trans (mul_le_mul_of_nonneg_right (le_max_left C D)
      (Real.rpow_nonneg (tr.a_pos _).le _))
  · exact (w i N).trans (mul_le_mul_of_nonneg_right (le_max_right C D)
      (Real.rpow_nonneg (tr.a_pos _).le _))

theorem build (h : Priced tr s J) (b : Lift B) :
    ∃! R : Renormalization tr, fam R = combine (switched s J B) := by
  obtain ⟨R,e⟩ := (priced_switch h b).exists_ren
  refine ⟨R,e,fun S g => ?_⟩
  apply ren_ext
  exact fun i N V γ => congrArg (fun f : Label →ₗ[ℂ] Fam => f V i N γ) (g.trans e.symm)

end WeightTurn

#print axioms WeightTurn.switched_at
#print axioms WeightTurn.priced_switch
#print axioms WeightTurn.build
