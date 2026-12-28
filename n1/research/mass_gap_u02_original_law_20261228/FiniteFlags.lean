import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fin.Tuple.Basic
import XuGap.SourceHierarchy
import Mathlib.Tactic.Linarith

/-!
# Complete finite histories of local tests

At depth j a flag may depend on the entire length-j history and the
configuration. Its two branches are complementary, including the two
degenerate choices zero and one. Independence is unnecessary.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {X : Type*} [MeasurableSpace X]

structure FlagRule (X : Type*) [MeasurableSpace X] where
  weight : (j : ℕ) → (Fin j → Bool) → X → ℝ
  measurable : ∀ j b, Measurable (weight j b)
  bounds : ∀ j b x, weight j b x ∈ Set.Icc (0 : ℝ) 1

def hardFlags (s : (j : ℕ) → (Fin j → Bool) → Set X)
    (h : ∀ j b, MeasurableSet (s j b)) : FlagRule X where
  weight j b := (s j b).indicator (fun _ => (1 : ℝ))
  measurable j b := measurable_const.indicator (h j b)
  bounds j b x := by
    by_cases hx : x ∈ s j b <;> simp [hx]

def flagWeight (F : FlagRule X) : (j : ℕ) → (Fin j → Bool) → X → ℝ
  | 0, _, _ => 1
  | j+1, b, x =>
    let p := fun i : Fin j => b i.castSucc
    let w := F.weight j p x
    flagWeight F j p x * (if b (Fin.last j) then w else 1-w)

theorem flagWeight_measurable (F : FlagRule X) (j : ℕ) (b : Fin j → Bool) :
    Measurable (flagWeight F j b) := by
  induction j with
  | zero =>
    simp only [show flagWeight F 0 b = fun _ => 1 from rfl]
    exact measurable_const
  | succ j ih =>
    let p := fun i : Fin j => b i.castSucc
    have hm := F.measurable j p
    have hl := ih p
    change Measurable (fun x => flagWeight F j p x *
      (if b (Fin.last j) then F.weight j p x else 1-F.weight j p x))
    cases h : b (Fin.last j)
    · exact hl.mul (measurable_const.sub hm)
    exact hl.mul hm

theorem flagWeight_bounds (F : FlagRule X) (j : ℕ) (b : Fin j → Bool) (x : X) :
    flagWeight F j b x ∈ Set.Icc (0 : ℝ) 1 := by
  induction j with
  | zero => simp [flagWeight]
  | succ j ih =>
    let p := fun i : Fin j => b i.castSucc
    obtain ⟨h0,h1⟩ := F.bounds j p x
    obtain ⟨ha,hb⟩ := ih p
    have hi : (if b (Fin.last j) then F.weight j p x else 1-F.weight j p x)
        ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> constructor <;> linarith
    exact ⟨mul_nonneg ha hi.1,(mul_le_of_le_one_right ha hi.2).trans hb⟩

theorem flagWeight_snoc (F : FlagRule X) (j : ℕ) (b : Fin j → Bool) (t : Bool) (x : X) :
    flagWeight F (j+1) (Fin.snoc b t) x =
      flagWeight F j b x * (if t then F.weight j b x else 1-F.weight j b x) := by
  simp [flagWeight]

theorem flagWeight_total (F : FlagRule X) (j : ℕ) (x : X) :
    ∑ b : Fin j → Bool, flagWeight F j b x = 1 := by
  induction j with
  | zero => simp [flagWeight]
  | succ j ih =>
    let e : (Fin j → Bool) × Bool ≃ (Fin (j+1) → Bool) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))
    rw [← e.sum_comp,Fintype.sum_prod_type]
    refine Eq.trans ?_ ih
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_bool]
    change flagWeight F (j+1) (Fin.snoc b true) x +
      flagWeight F (j+1) (Fin.snoc b false) x = _
    simp [flagWeight_snoc,mul_sub]

end XuGap

#print axioms XuGap.flagWeight_measurable
#print axioms XuGap.flagWeight_bounds
#print axioms XuGap.flagWeight_snoc
#print axioms XuGap.flagWeight_total
