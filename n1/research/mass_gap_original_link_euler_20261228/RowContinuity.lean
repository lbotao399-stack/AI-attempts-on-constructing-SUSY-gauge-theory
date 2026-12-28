import XuGap.LinkRows

/-!
# Separate control of the two pieces of the source derivative
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {l : Link r.geometry.n} {a : Fin 3} {k : ℕ}
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}

theorem link_ci_sum {I X : Type*} [TopologicalSpace X] {p : X} {F : I → X → ℂ}
    (s : Finset I) (h : ∀ i ∈ s, ContinuousAt (F i) p) :
    ContinuousAt (fun x => ∑ i ∈ s, F i x) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem link_bare_continuous (l : Link r.geometry.n) (a : Fin 3)
    {V : r.gaugeConfig} (hv : signBall V) (hb : ∀ i j, ContinuousAt (fun U => B U i j) V) :
    ContinuousAt (bareSource r B) V := by
  have ht : PathC1 (fun p : ℝ × r.gaugeConfig => bareSource r B p.2) (0,V) := by
    refine pathC1_slotWord (slotOrder r.geometry.n) (slotCount_pos _)
      (A := fun p => actualU1Form r p.2) (R := fun p => B p.2) ?_ ?_
    · intro i j
      have ha : LinkC1 l a (fun U => actualU1Form r U i j) :=
        fun p h => (linkForm_C1 r l a p h).entry i j
      exact pathC1_static (w := fun U => actualU1Form r U i j) (linkValue_continuous ha hv)
    · exact fun i j => pathC1_static (w := fun U => B U i j) (hb i j)
  exact ht.value.comp (f := fun U => ((0:ℝ),U)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem LinkRows.rowsContinuous (hb : LinkRows r l a B) {V : r.gaugeConfig} (hv : signBall V) :
    ContinuousAt (bareRowsTerm r l a B) V := by
  unfold bareRowsTerm
  apply link_ci_sum
  intro i _
  refine link_bare_continuous (r := r) (B := fun U => (B U).updateRow i
    (linkRowsSpeed r l a B U i)) l a hv ?_
  intro j b
  by_cases h : j = i
  · simp only [h,updateRow_apply,if_pos rfl]
    exact linkAction_continuous (hb i b) hv
  · simp only [updateRow_apply,if_neg h]
    exact linkValue_continuous (hb j b) hv

theorem LinkRows.kineticContinuous (hb : LinkRows r l a B) {V : r.gaugeConfig}
    (hv : signBall V) : ContinuousAt (bareKineticTerm r l a B) V := by
  unfold bareKineticTerm slotPair
  refine continuousAt_const.mul (link_ci_sum _ (fun i _ => link_ci_sum _ (fun j _ => ?_)))
  have hd := linkAction_continuous (linkForm_C1 r l a) hv
  refine ContinuousAt.mul ?_ ?_
  · let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact L.continuous.continuousAt.comp hd
  refine link_bare_continuous (r := r)
    (B := fun U => appendedRows (B U) (Pi.single i 1) (Pi.single j 1)) l a hv ?_
  intro m b
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ m
  · intro c
    simp only [appendedRows,Fin.append_left]
    exact linkValue_continuous (hb c b) hv
  intro c
  simp only [appendedRows,Fin.append_right]
  exact continuousAt_const

end XuGap

#print axioms XuGap.link_ci_sum
#print axioms XuGap.link_bare_continuous
#print axioms XuGap.LinkRows.rowsContinuous
#print axioms XuGap.LinkRows.kineticContinuous
