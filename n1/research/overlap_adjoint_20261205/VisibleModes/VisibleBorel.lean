import VisibleModes.VisibleLow

/-! Measure the actual strict-cut support on the common draw.
The cut uses no measurable enumeration of the eigenspaces. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3300000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (s : ActualU1ResidualStage)
    (D : SeaDraw s.reference Ω) (hr : 0 < s.rho)
    (X : Ω → Matrix (Fin n) s.reference.slots ℂ)
    (hm : ∀ i, Measurable fun ω => X ω i)
local notation "R" => s.reference
local notation "ν" => PositiveHistory.sea s.reference D.law D.links s.mass

theorem visible_contract_borel {ι : Type} (f : Ω → ι × ι → ℂ)
    (hf : ∀ p, Measurable fun ω => f ω p) (l : List ι) :
    Measurable (fun ω => sea_contract (f ω) l) := by
  have hp (q : List (ι × ι)) : Measurable (fun ω => (q.map (f ω)).prod) := by
    induction q with
    | nil => simp only [List.map_nil,List.prod_nil]; exact measurable_const
    | cons i t ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (hf i).mul ih
  unfold sea_contract
  induction sea_wicks l with
  | nil => simp only [List.map_nil,List.sum_nil]; exact measurable_const
  | cons e L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (measurable_const.mul (hp e.2)).add ih

include hm in
theorem visible_lines_borel (p : ℝ → Prop) [DecidablePred p] (hp : MeasurableSet {c | p c})
    (i j : Fin n) :
    Measurable (fun ω => ∑ t ∈ heights R (D.links ω) with p (Real.sqrt t),
      sea_at (D.links ω) s.mass t (X ω i) (X ω j)) := by
  let F := fun ω c => (((X ω i ᵥ* bAtom R (D.links ω) (c^2)) ᵥ*
    sea_K_extension R s.mass (D.links ω)) ᵥ* (-charge)) ⬝ᵥ X ω j
  have hF (c : Ω → ℝ) (hc : Measurable c) : Measurable (fun ω => F ω (c ω)) := by
    have a := sea_history_vec R (hm i) (sea_projector_borel R D.links D.measurable c hc)
    have z := sea_history_vec R a (A:=fun ω => sea_K_extension R s.mass (D.links ω))
      (fun k l => (sea_K_borel R s.mass k l).comp D.measurable)
    exact sea_history_dot R (sea_history_vec R z (A:=fun _ => -charge)
      (fun _ _ => measurable_const)) (hm j)
  have e (ω : Ω) : (∑ t ∈ heights R (D.links ω) with p (Real.sqrt t),
      sea_at (D.links ω) s.mass t (X ω i) (X ω j)) =
      ∑ t ∈ heights R (D.links ω), if p (Real.sqrt t) then F ω (Real.sqrt t) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := ((mem_heights R t).mp ht).1
    simp only [F,Real.sq_sqrt (heights_unit R ht).1,bAtom_eq R h,sea_K_active R _ _ h,
      Matrix.vecMul_vecMul,sea_at,mul_assoc]
  simp_rw [e]
  apply sea_history_total R D.links D.measurable
  intro t ht
  have a := Real.continuous_sqrt.measurable.comp ht
  exact Measurable.ite (a hp) (hF _ a) measurable_const

include hm in
theorem visible_low_borel (b : ℝ) : Measurable (fun ω => visible_low s (D.links ω) (X ω) b) := by
  refine visible_contract_borel _ (fun ij => ?_) _
  exact visible_lines_borel s D X hm (fun c => c < s.reference.spacing*b) measurableSet_Iio ij.1 ij.2

include hm in
theorem visible_full_borel : Measurable (fun ω => visible_full s (D.links ω) (X ω)) := by
  refine visible_contract_borel _ (fun ij => ?_) _
  simpa using visible_lines_borel s D X hm
    (fun _ => True) (by simp) ij.1 ij.2

#print axioms XuGap.visible_contract_borel
#print axioms XuGap.visible_lines_borel
#print axioms XuGap.visible_low_borel
#print axioms XuGap.visible_full_borel
end XuGap
