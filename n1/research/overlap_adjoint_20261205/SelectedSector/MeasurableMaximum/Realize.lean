import MeasurableMaximum.Select

/-! The original ordered word is jointly continuous in the matrix entries and the source rows. Bounded physical tests fit in a compact coordinate ball. -/
namespace XuGap.MeasurableMaximum
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ

theorem continuous_word {X : Type} [TopologicalSpace X] {j : ℕ}
    {A : X → Matrix (Fin j) (Fin j) ℂ} {F : X → Fin k → Fin j → ℂ}
    (ha : ∀ i l, Continuous (fun x => A x i l))
    (hf : ∀ i l, Continuous (fun x => F x i l)) :
    Continuous (fun x => orderedWord j k (A x) (F x)) := by
  by_cases h : j = 0
  · simp only [orderedWord,dif_pos h]
    exact continuous_const
  by_cases e : k ≤ j ∧ (j-k)%2=0
  · simp only [orderedWord,dif_neg h,if_pos e]
    apply Continuous.div_const
    refine continuous_finsetSum _ (fun π _ => Continuous.mul ?_ ?_)
    · exact continuous_const.mul (continuous_finsetProd _ (fun i _ => hf i _))
    exact continuous_finsetProd _ (fun _ _ => ha _ _)
  simp only [orderedWord,dif_neg h,if_neg e]
  exact continuous_const

theorem continuous_length {ι : Type} [Fintype ι] :
    Continuous (fun f : ι → ℂ => length f) := by
  simp only [length,EuclideanSpace.norm_eq]
  exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)).sqrt

theorem entry {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι) : ‖f i‖ ≤ length f := by
  apply le_of_sq_le_sq _ (OrderedBound.positive f)
  rw [OrderedBound.length_sq]
  exact Finset.single_le_sum (f:=fun j => ‖f j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem bounded (F : Y) (h : ∀ i, length (F i) ≤ 1) :
    F ∈ Metric.closedBall (0:Y) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => (entry _ j).trans (h i)

end

/-! Keep the gauge factor, ordered skew matrix, row projections and required complex value as parameters of one closed constraint. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
local notation "X" => ℝ × (Fin (slotCount n) → Fin (slotCount n) → ℂ) × (Fin k × Slot n × Slot n → ℂ) × ℂ
local notation "B" => Subtype (fun v => v ∈ Metric.closedBall (0 : Fin k → Slot n → ℂ) 1)
local notation "J" => Equiv.symm (slotOrder n)

def constraints : Set (X × B) :=
  {x | (∀ i, length (x.2.val i) ≤ 1) ∧
    (∀ i, x.2.val i ᵥ* Matrix.of (fun j l => x.1.2.2.1 (i,j,l)) = x.2.val i) ∧
    (x.1.1:ℂ) * orderedWord N k (Matrix.of x.1.2.1)
      (fun i l => x.2.val i (J l)) = x.1.2.2.2}

theorem closed : IsClosed (constraints (n:=n) (k:=k)) := by
  let F : X × B → Y := fun x => x.2.val
  have hF : Continuous F := continuous_subtype_val.comp continuous_snd
  have e (i : Fin k) : Continuous (fun x => F x i) := (continuous_apply i).comp hF
  have h (i : Fin k) (l : I) : Continuous (fun x => F x i l) :=
    (continuous_apply l).comp (e i)
  unfold constraints
  rw [Set.setOf_and,Set.setOf_and,Set.setOf_forall,Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter (fun i => ?_)) (IsClosed.inter
    (isClosed_iInter (fun i => ?_)) (isClosed_eq ?_ (by fun_prop)))
  · exact isClosed_le (continuous_length.comp (e i)) continuous_const
  · refine isClosed_eq (continuous_pi fun l => ?_) (e i)
    refine continuous_finsetSum _ fun j _ => (h i j).mul ?_
    simp only [Matrix.of_apply]
    fun_prop
  refine Continuous.mul (by fun_prop) (continuous_word
    (A:=fun x : X × B => Matrix.of x.1.2.1)
    (F:=fun x i l => F x i (J l)) (fun i l => ?_) (fun i l => h i (J l)))
  simp only [Matrix.of_apply]
  fun_prop

end

/-! Simultaneously choose bounded measurable source rows satisfying all slot projections and the specified complex word pointwise. All inputs retain their original gauge density. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ}
local notation "I" => Slot n
local notation "N" => slotCount n
local notation "Y" => Fin k → Slot n → ℂ
local notation "X" => ℝ × (Fin (slotCount n) → Fin (slotCount n) → ℂ) × (Fin k × Slot n × Slot n → ℂ) × ℂ
local notation "B" => Subtype (fun v => v ∈ Metric.closedBall (0 : Fin k → Slot n → ℂ) 1)
local notation "J" => Equiv.symm (slotOrder n)
variable [NeZero n] (β : ℝ)
    (P : Config n → Fin k → Op n) (hP : ∀ i j l, Measurable (fun U => P U i j l))
    (z : Config n → ℂ) (hz : Measurable z)
    (full : ∀ U, ∃ F : Fin k → Slot n → ℂ, (∀ i, length (F i) ≤ 1) ∧
      (∀ i, F i ᵥ* P U i = F i) ∧
      (gaugeDensity β U : ℂ) * fieldWord U masslessTuning k F = z U)

def data (U : Config n) : X :=
  (gaugeDensity β U, fun i j => orderedMatrix (majoranaMatrix U masslessTuning) i j,
    fun t => P U t.1 t.2.1 t.2.2,z U)

include hP hz

theorem measurable : Measurable (data β P z) :=
  (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.prodMk
    ((measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
       WeightedTree.entry masslessTuning _ _).prodMk
       ((measurable_pi_lambda _ fun t : Fin k × Slot n × Slot n => hP t.1 t.2.1 t.2.2).prodMk hz))

include full

theorem realize :
    ∃ F : Config n → Fin k → Slot n → ℂ,
      (∀ i, BareBound.BoundedRow (fun U => F U i)) ∧
      ∀ U, (∀ i, length (F U i) ≤ 1) ∧ (∀ i, F U i ᵥ* P U i = F U i) ∧
        (gaugeDensity β U : ℂ) * fieldWord U masslessTuning k (F U) = z U := by
  haveI : Nonempty B := ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩⟩
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Y) 1)
  have h (U : Config n) : ∃ y : B, (data β P z U,y) ∈ constraints := by
    obtain ⟨F,b,e,t⟩ := full U
    exact ⟨⟨F,bounded F b⟩,b,e,t⟩
  letI : Countable (Slot n) := inferInstance
  letI : Countable (Fin k × I × I) := inferInstance
  letI : BorelSpace (Fin k × I × I → ℂ) := Pi.borelSpace
  obtain ⟨F,a,b⟩ := select _ (measurable β P hP z hz) _ closed h
  refine ⟨fun U => (F U).val,fun i => ⟨fun j => ?_,1,fun U j => ?_⟩,fun U => b U⟩
  · exact (measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp a))
  exact (entry _ j).trans ((b U).1 i)

end

end
end XuGap.MeasurableMaximum
#print axioms XuGap.MeasurableMaximum.continuous_word
#print axioms XuGap.MeasurableMaximum.continuous_length
#print axioms XuGap.MeasurableMaximum.entry
#print axioms XuGap.MeasurableMaximum.bounded
#print axioms XuGap.MeasurableMaximum.constraints
#print axioms XuGap.MeasurableMaximum.closed
#print axioms XuGap.MeasurableMaximum.data
#print axioms XuGap.MeasurableMaximum.measurable
#print axioms XuGap.MeasurableMaximum.realize
