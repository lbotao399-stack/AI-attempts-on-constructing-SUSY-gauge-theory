import PairedCells.Mixed

/-! Pointwise eventual equality transfers to each finite Gram spectrum simultaneously. The eigenbasis need never be chosen measurably. -/
namespace XuGap.CellMeasure
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix ι ι ℂ)] [BorelSpace (Matrix ι ι ℂ)]
local notation "Mat" => Matrix ι ι ℂ

omit [MeasurableSpace (Matrix ι ι ℂ)] [BorelSpace (Matrix ι ι ℂ)] in
theorem stabilize (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ x, ∀ᶠ j in atTop, f j x = g x) (A : Mat) :
    ∀ᶠ j in atTop, cfc (f j) (star A*A) = cfc g (star A*A) := by
  have a : ∀ᶠ j in atTop, ∀ i, f j (ModeProduct.spectrum A i) = g (ModeProduct.spectrum A i) :=
    eventually_all.mpr (fun _ => h _)
  filter_upwards [a] with j hj
  rw [ModeProduct.evaluate,ModeProduct.evaluate]
  exact congrArg (PowerTrace.along _) (funext hj)

theorem transfer (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (m : ∀ i, Measurable (fun A : Mat => cfc (f i) (star A*A)))
    (h : ∀ x, ∀ᶠ j in atTop, f j x = g x) :
    Measurable (fun A : Mat => cfc g (star A*A)) := by
  refine measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr fun A => ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [stabilize f g h A] with j hj using hj.symm

def ramp (b : ℝ) (j : ℕ) (x : ℝ) : ℝ := max 0 (1-j*max 0 (x-b))

theorem limit (b x : ℝ) :
    ∀ᶠ j in atTop, ramp b j x = (Set.Iic b).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ≤ b
  · exact Eventually.of_forall fun j => by
      simp [ramp,max_eq_left (sub_nonpos.mpr h),Set.indicator_of_mem (show x ∈ Set.Iic b from h)]
  have d : 0 < x-b := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(x-b))
  filter_upwards [eventually_ge_atTop m] with j hj
  have a : 1 ≤ (j:ℝ)*(x-b) :=
    (div_le_iff₀ d).mp (hm.le.trans (Nat.cast_le.mpr hj))
  rw [ramp,max_eq_right d.le,max_eq_left (sub_nonpos.mpr a),
    Set.indicator_of_notMem (show x ∉ Set.Iic b from h)]

theorem cut (b : ℝ) :
    Measurable (fun A : Mat => cfc ((Set.Iic b).indicator (fun _ => (1:ℝ))) (star A*A)) := by
  refine transfer (ramp b) _ (fun j => ?_) (limit b)
  have h : Continuous (fun A : Mat => star A * A) := continuous_star.mul continuous_id
  have f : Continuous (ramp b j) := by unfold ramp; fun_prop
  exact (h.cfc_of_mem_nhdsSet (s:=Set.univ) _ Filter.univ_mem
    (fun M => (ModeProduct.hermitian M).isSelfAdjoint) f.continuousOn).measurable

end

/-! The projection for every Borel cell is measurable as a matrix function. Disjoint unions stabilize on every finite Gram spectrum. -/
section
open Matrix MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix ι ι ℂ)] [BorelSpace (Matrix ι ι ℂ)]
local notation "Mat" => Matrix ι ι ℂ

local notation "χ" => fun E : Set ℝ => Set.indicator E (fun _ => (1:ℝ))
local notation "proj" => fun (E : Set ℝ) (A : Mat) => cfc (χ E) (star A*A)

omit [MeasurableSpace (Matrix ι ι ℂ)] [BorelSpace (Matrix ι ι ℂ)] in
theorem finite (E : ℕ → Set ℝ) (s : Finset ℕ) (A : Mat) :
    cfc (fun x => ∑ i ∈ s, χ (E i) x) (star A*A) = ∑ i ∈ s, proj (E i) A := by
  induction s using Finset.induction_on with
  | empty => simp [ModeProduct.evaluate,PowerTrace.along]
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    rw [← ih,ModeProduct.evaluate,ModeProduct.evaluate,ModeProduct.evaluate,PowerTrace.add]

theorem union_limit (E : ℕ → Set ℝ) (p : Pairwise (Function.onFun Disjoint E)) (x : ℝ) :
    ∀ᶠ j in atTop, (∑ i ∈ Finset.range j, χ (E i) x) = χ (⋃ i, E i) x := by
  by_cases h : x ∈ ⋃ i, E i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    filter_upwards [eventually_gt_atTop i] with j hj
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hj) (fun l _ t =>
      Set.indicator_of_notMem (fun a => Set.disjoint_left.mp (p t) a hi) _),
      Set.indicator_of_mem hi,Set.indicator_of_mem h]
  have a (i : ℕ) : x ∉ E i := fun b => h (Set.mem_iUnion.mpr ⟨i,b⟩)
  exact Eventually.of_forall fun j => by
    simp [Set.indicator_of_notMem h,Set.indicator_of_notMem (a _)]

theorem projection (E : Set ℝ) (h : MeasurableSet E) : Measurable (proj E) := by
  refine MeasurableSpace.induction_on_inter (C:=fun s _ => Measurable (proj s))
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_ ?_ ?_ E h
  · have z : proj ∅ = fun _ : Mat => (0:Mat) := by
      funext A
      simp
    rw [z]
    exact measurable_const
  · rintro _ ⟨b,rfl⟩
    exact cut b
  · intro s _ m
    have z : proj sᶜ = fun A : Mat => 1 - proj s A := by
      funext A
      dsimp only
      rw [ModeProduct.evaluate,ModeProduct.evaluate,← PowerTrace.one (ModeProduct.frame A),
        PowerTrace.sub]
      congr 1
      funext i
      by_cases y : ModeProduct.spectrum A i ∈ s <;> simp [Set.indicator,y]
    rw [z]
    exact measurable_const.sub m
  intro f p _ m
  refine transfer (fun j x => ∑ i ∈ Finset.range j, χ (f i) x) _
    (fun j => ?_) (union_limit f p)
  simp only [finite]
  exact Finset.measurable_fun_sum _ (fun i _ => m i)

end

end
end XuGap.CellMeasure
#print axioms XuGap.CellMeasure.stabilize
#print axioms XuGap.CellMeasure.transfer
#print axioms XuGap.CellMeasure.ramp
#print axioms XuGap.CellMeasure.limit
#print axioms XuGap.CellMeasure.cut
#print axioms XuGap.CellMeasure.finite
#print axioms XuGap.CellMeasure.union_limit
#print axioms XuGap.CellMeasure.projection
