import ChargeLimit.BLCovariance

/-! A rectangular Neumann mesh with no artificial wrap-around bond. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
abbrev Key (I : Type) (n : ℕ+) := I → ZMod n.val
abbrev Space (I : Type) := I → ℝ
variable {k l : Key I n} {x y : Space I} {i j : I}

def step (i : I) : Equiv.Perm (Key I n) := Equiv.addRight (Pi.single i 1)

lemma step_eq (i : I) (k : Key I n) : step i k i = k i + 1 := by
  change k i + (Pi.single i 1 : Key I n) i = _
  rw [Pi.single_eq_same]

lemma step_ne (e : i ≠ j) (k : Key I n) : step j k i = k i := by
  change k i + (Pi.single j 1 : Key I n) i = _
  rw [Pi.single_eq_of_ne e,add_zero]

def box (I : Type) (n : ℕ+) : Grid I (Key I n) where
  step := step
  live i k := (k i).val + 1 < n.val
  commute i j k := add_right_comm k _ _
  transverse := fun e k => by rw [step_ne e]

lemma val_step (ok : (box I n).live i k) : (step i k i).val = (k i).val+1 := by
  have ho : (k i).val + 1 < n.val := ok
  have he := ZMod.val_one'' (show n.val ≠ 1 by omega)
  rw [step_eq,ZMod.val_add,he,Nat.mod_eq_of_lt ho]

lemma unstep (i : I) (k : Key I n) (h : 0 < (k i).val) :
    ∃ l : Key I n, step i l = k ∧ (box I n).live i l ∧ (l i).val + 1 = (k i).val := by
  let l := Function.update k i (((k i).val-1:ℕ) : ZMod n.val)
  have hn := ZMod.val_lt (k i)
  have he : (l i).val + 1 = (k i).val := by
    rw [show l i = _ from Function.update_self _ _ _,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have ho : (box I n).live i l := he.trans_lt hn
  refine ⟨l,?_,ho,he⟩
  funext j
  by_cases hj : j = i
  · subst j
    exact ZMod.val_injective _ ((val_step ho).trans he)
  rw [step_ne hj]
  exact Function.update_of_ne hj _ _

end ChargeLimit.Brascamp.Mesh
