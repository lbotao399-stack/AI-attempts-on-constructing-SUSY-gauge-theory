import ActualOldNativeGeneratedSelectedRowRebound432
import ActualOldNativeHeldTreeOneUnified432
import Step05ActualFirstSelectedGramRowEnergyUnified432

/-! Actual OLD original active-mask structural deletion, before
local curvature estimate. No assertion that all neighboring candidate
rows are selected near the active-mask boundary. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeUnselectedPotentialDisjoint432
    (potential:R→Finset (Link N.val))(p:R)
    (hsel:actualGeneratedSelectedRow sites L r tree potential p=false)
    (q:Col)(hq:q∈(Win).active):
    q.1∉potential p:=by
  classical
  intro hp
  have hActive:actualActiveLink sites L r tree q.1=true:=by
    change q ∈ (Finset.univ.filter fun c : Col => actualActiveLink sites L r tree c.1 = true) at hq
    exact (Finset.mem_filter.mp hq).2
  have hh:actualGeneratedSelectedRow sites L r tree potential p=true:=by
    simp only [actualGeneratedSelectedRow,decide_eq_true_eq]
    exact ⟨q.1,hp,hActive⟩
  rw [hsel] at hh
  contradiction

/-- Literal old one-selected-Gram row action is zero for every
unselected possible occurrence if its raw coefficient is supported
on the true original potential, as in B7's selected affine source.
No assumption of numerical zeros on selected neighboring rows. -/
theorem actualOldNativeUnselectedPhysicalRowZero432
    (A:Rows Col R)(potential:R→Finset (Link N.val))(p:R)
    (hsel:actualGeneratedSelectedRow sites L r tree potential p=false)
    (hOutside:∀q:Col,q.1∉potential p→A.L p q=0)(v:Col→ℝ):
    (actualFirstSelectedRowMatrix432 Win A *ᵥ v) p=0:=by
  apply actualFirstUnselectedRow_zero432
  intro q hq
  exact hOutside q (actualOldNativeUnselectedPotentialDisjoint432 N M L sites r tree potential p hsel q hq)

/-- The actual flat reference row may be kept even when its candidate
row is not selected in the curved chart. The same zero-extended
active input gives zero by the common structural potential. -/
theorem actualOldNativeUnselectedFlatActionZero432
    (potential:R→Finset (Link N.val))(p:R)
    (hsel:actualGeneratedSelectedRow sites L r tree potential p=false)
    (flat:Matrix R Col ℝ)(hOutside:∀q:Col,q.1∉potential p→flat p q=0)
    (v:Col→ℝ):
    (flat *ᵥ (fun q=>if q∈(Win).active then v q else 0)) p=0:=by
  classical
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq:q∈(Win).active
  · simp only [hq,if_true]
    rw [hOutside q (actualOldNativeUnselectedPotentialDisjoint432 N M L sites r tree potential p hsel q hq),zero_mul]
  · simp [hq]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnselectedPotentialDisjoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnselectedPhysicalRowZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnselectedFlatActionZero432
