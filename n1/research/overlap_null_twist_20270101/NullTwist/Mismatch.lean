import NullTwist.Shift

/-! A fixed tested label already detects the failure of the coefficient identity. The mismatch occurs at every period for every sufficiently fine cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R S : Renormalization tr} {b : Label →ₗ[ℂ] ℂ}

theorem Shift.component (h : Shift R S b) (hb : b seed = 1) (i N : ℕ) (e : tr.a N ≤ 1) :
    S.ren i N (project (-1) seed) [] =
      R.ren i N (project (-1) seed) [] + (4:ℂ) • invisible := by
  have d := congrArg (fun F : Fam => F i N []) (h (project (-1) seed))
  rw [seed_project,map_smul b,hb] at d
  rw [seed_project]
  simpa only [Pi.add_apply,Pi.smul_apply,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul,mul_one,perturb,if_pos e,Finsupp.single_eq_same] using d

theorem Shift.fails (h : Shift R S b) (hb : b seed = 1)
    {G : Set Label} (g : seed ∈ G) (i N : ℕ) (e : tr.a N ≤ 1) (a : Matched R i N G) :
    ¬ Matched S i N G := by
  intro m
  have hz : Root (-1) := Or.inr (Or.inl rfl)
  have p := m seed g (-1) hz []
  rw [h.component hb i N e,map_add,map_smul,invisible_quarter,a seed g _ hz,
    smul_add] at p
  have d : (8:ℂ) • invisible = 0 := by
    calc
      _ = (4:ℂ) • invisible - (-1:ℂ) • (4:ℂ) • invisible := by module
      _ = 0 := sub_eq_zero.mpr (add_left_cancel p)
  exact invisible_ne ((smul_eq_zero.mp d).resolve_left (by norm_num))

theorem Shift.never (h : Shift R S b) (hb : b seed = 1) (a : Aligned R)
    {G : Set Label} (g : seed ∈ G) : ¬ Late S G := by
  intro l
  obtain ⟨i,hi⟩ := l.exists
  obtain ⟨N,m,e⟩ := (hi.and (tr.a_lim.eventually (gt_mem_nhds zero_lt_one))).exists
  exact h.fails hb g i N e.le (a.matched i N G) m

end NullTwist

#print axioms NullTwist.Shift.component
#print axioms NullTwist.Shift.fails
#print axioms NullTwist.Shift.never
