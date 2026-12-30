import SourceGram

/-! Compact strict-half core. A finite torus has a second reflection plane,
so its finite-comparison statement cannot be applied to all unbounded Schwartz
half tests. This core has a proved lower margin and finite-family upper bound.
Schwartz cutoff convergence / canonical distribution continuity remains the
separate extension input; no finite-cutoff equality is claimed. -/
open scoped SchwartzMap Topology
namespace Step18.Canonical
noncomputable section

abbrev CompactHalfWord (axis : Fin 4) (u : ℝ) :=
  {w : HalfWord axis u // HasCompactSupport w.val.test}

/-- Positive distance from the first plane follows from compactness, not from
assuming pairwise different coordinates. -/
theorem compact_positive_margin (w : Word) (axis : Fin 4) (u : ℝ)
    (hw : w.Positive axis u) (hc : HasCompactSupport w.test) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport w.test, ∀ j, u+δ ≤ x j axis := by
  classical
  have hslot : ∀ j : Fin w.length, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ tsupport w.test, u+δ ≤ x j axis := by
    intro j
    by_cases hs : (tsupport w.test).Nonempty
    · obtain ⟨x,hx,hmin⟩ := hc.isCompact.exists_isMinOn hs
        (f := fun x => x j axis) (by fun_prop)
      refine ⟨x j axis-u, sub_pos.mpr (hw x hx j), ?_⟩
      intro y hy
      have hm : x j axis ≤ y j axis := hmin hy
      linarith
    · refine ⟨1,by norm_num,?_⟩
      intro x hx
      exact (hs ⟨x,hx⟩).elim
  choose δ hδ hbound using hslot
  by_cases hk : w.length = 0
  · refine ⟨1,by norm_num,?_⟩
    intro x hx j
    have := j.isLt
    omega
  · haveI : Nonempty (Fin w.length) := ⟨⟨0,Nat.pos_of_ne_zero hk⟩⟩
    obtain ⟨j,hj,hmin⟩ := Finset.univ.exists_min_image δ Finset.univ_nonempty
    refine ⟨δ j,hδ j,?_⟩
    intro x hx i
    have hmi := hmin i (Finset.mem_univ i)
    have hbi := hbound i x hx
    linarith

/-- One joint test with compact support has a finite normal-coordinate bound. -/
theorem compact_coordinate_bound (w : Word) (axis : Fin 4)
    (hc : HasCompactSupport w.test) :
    ∃ B : ℝ, ∀ x ∈ tsupport w.test, ∀ j, x j axis ≤ B := by
  obtain ⟨B,hB⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨B,?_⟩
  intro x hx j
  calc
    x j axis ≤ ‖x j axis‖ := Real.le_norm_self _
    _ ≤ ‖x j‖ := PiLp.norm_apply_le (x j) axis
    _ ≤ ‖x‖ := norm_le_pi_norm x j
    _ ≤ B := hB x hx

/-- A single sufficiently distant second plane works for every word in each
fixed finite family. The threshold depends on that family, not on all tests. -/
theorem finite_compact_upper_bound {n : ℕ} (axis : Fin 4) (u : ℝ)
    (w : Fin n → CompactHalfWord axis u) :
    ∃ B : ℝ, ∀ i x, x ∈ tsupport (w i).val.val.test → ∀j, x j axis < B := by
  classical
  have hbound : ∀ i, ∃ B : ℝ, ∀ x ∈ tsupport (w i).val.val.test, ∀j, x j axis ≤ B :=
    fun i => compact_coordinate_bound _ axis (w i).property
  choose B hB using hbound
  refine ⟨(∑ i, |B i|)+1,?_⟩
  intro i x hx j
  have hs : |B i| ≤ ∑ t, |B t| := Finset.single_le_sum (fun t ht => abs_nonneg (B t)) (Finset.mem_univ i)
  exact lt_of_le_of_lt ((hB i x hx j).trans ((le_abs_self _).trans hs)) (lt_add_one _)

/-- Exact criterion for a test to fit between both finite reflection planes. -/
def Word.InSlab (w : Word) (axis : Fin 4) (u q : ℝ) : Prop :=
  ∀ x ∈ tsupport w.test, ∀ j, u < x j axis ∧ x j axis < q

theorem finite_compact_eventual_slab {n : ℕ} (axis : Fin 4) (u : ℝ)
    (w : Fin n → CompactHalfWord axis u) :
    ∃ B : ℝ, ∀ q ≥ B, ∀i, (w i).val.val.InSlab axis u q := by
  obtain ⟨B,hB⟩ := finite_compact_upper_bound axis u w
  refine ⟨B,?_⟩
  intro q hq i x hx j
  exact ⟨(w i).val.property x hx j, (hB i x hx j).trans_le hq⟩

/-- The unit word belongs to the compact core (its configuration space is a point). -/
theorem emptyTest_hasCompactSupport : HasCompactSupport emptyTest := by
  apply (isCompact_singleton (x := (0 : Configuration 0))).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)

def emptyCompactHalfWord (axis : Fin 4) (u : ℝ) : CompactHalfWord axis u :=
  ⟨emptyHalfWord axis u, emptyTest_hasCompactSupport⟩

def translateHomeomorph (k : ℕ) (v : Paper.Space) : Configuration k ≃ₜ Configuration k where
  toFun x := fun j => x j-v
  invFun x := fun j => x j+v
  left_inv := by intro x; funext j; simp
  right_inv := by intro x; funext j; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem translateTest_hasCompactSupport {k : ℕ} (v : Paper.Space) (f : JointTest k)
    (hf : HasCompactSupport f) : HasCompactSupport (translateTest v f) :=
  hf.comp_homeomorph (translateHomeomorph k v)

def CompactHalfWord.translateNonnegative {axis : Fin 4} {u : ℝ}
    (w : CompactHalfWord axis u) (v : Paper.Space) (hv : 0 ≤ v axis) : CompactHalfWord axis u :=
  ⟨w.val.translateNonnegative v hv, translateTest_hasCompactSupport v _ w.property⟩

@[simp] theorem CompactHalfWord.translateNonnegative_zero {axis : Fin 4} {u : ℝ}
    (w : CompactHalfWord axis u) : w.translateNonnegative 0 (by simp) = w := by
  apply Subtype.ext
  exact HalfWord.translateNonnegative_zero _

@[simp] theorem CompactHalfWord.translateNonnegative_add {axis : Fin 4} {u : ℝ}
    (w : CompactHalfWord axis u) (v z : Paper.Space) (hv : 0 ≤ v axis) (hz : 0 ≤ z axis) :
    (w.translateNonnegative z hz).translateNonnegative v hv =
      w.translateNonnegative (v+z) (by simpa using add_nonneg hv hz) := by
  apply Subtype.ext
  exact HalfWord.translateNonnegative_add w.val v z hv hz


#print axioms compact_positive_margin
#print axioms compact_coordinate_bound
#print axioms finite_compact_upper_bound
#print axioms finite_compact_eventual_slab
end
end Step18.Canonical
