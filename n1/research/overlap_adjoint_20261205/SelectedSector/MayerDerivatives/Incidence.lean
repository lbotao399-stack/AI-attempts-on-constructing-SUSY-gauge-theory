import MayerDerivatives.Separate

/-! Every endpoint is among the retained reads. The site sum pays for each selected label and for the full diagonal tilt, counting an equal endpoint twice. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots regular successive)
open RatioDerivatives (Controlled)
open Filter Topology
open scoped ContDiff
variable {m n N : ℕ} {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D x : ℝ} {f : Config m → ℂ}
    {Γ : Type}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open PhysicalWindows (Coordinate cell roster radius)
open RatioSupport (uniform start)
open RatioDerivatives (Estimate Small)
open LocalRows (tau tau_nn)
open ColumnWeights (project)
open Matrix MeasureTheory
open scoped ENNReal
variable {l P : ℕ} [NeZero l] [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {β : ℂ} {g K : ℝ} {loc : I ↪ Coordinate (l*m)}
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
open ActualNativeFaceSelectorBall851 (Site)
open OccupiedCover (distance_self)
open RatioSupport (hit support hit_nn)
variable {H r : ℕ} {α σ : ℝ} (ha : 0 ≤ α)
    (u : Small l m H r loc α σ p)

omit [Fintype I] [DecidableEq I] in
include ha u in
theorem at_endpoint {q : RatioLabel (Coordinate (l*m)) I} {i : I} (h : i ∈ ratioEndpoints q) :
    let π := cell l m (AxialCopies.center l)
    p q ≤ hit π H r loc (π (loc i)) α p q := by
  intro π
  rw [hit,if_pos (RatioSupport.at_read π loc (IndependentRatios.read loc h) (by
    rw [distance_self]; exact Nat.zero_le _))]
  exact le_mul_of_one_le_left (u.1 _) (Real.one_le_exp_iff.mpr (by positivity))

omit [Fintype I] [DecidableEq I] in
include ha u in
theorem individual (q : RatioLabel (Coordinate (l*m)) I) :
    p q ≤ Real.exp (-(σ/400)*r) := by
  let π := cell l m (AxialCopies.center l)
  have h : start q ∈ ratioEndpoints q := by cases q <;> simp [start,ratioEndpoints]
  have b := u.2 (π (loc (start q)))
  exact (at_endpoint ha u h).trans ((b.1.le_tsum q (fun i _ => hit_nn π loc p u.1 i)).trans b.2)

variable [Fintype Γ]
omit [Fintype I] in
include ha u in
theorem budget (hσ : 0 < σ) (s : 32 * Real.exp (-(σ/400)*r) ≤ 1/(2*K)) :
    Budget lab p K := by
  classical
  refine ⟨u.1,fun q => (individual ha u q).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))),?_⟩
  have e (i : I) : (∑ j, if i ∈ ratioEndpoints (lab j) then p (lab j) else 0) ≤
      Real.exp (-(σ/400)*r) := by
    let π := cell l m (AxialCopies.center l)
    have a := u.2 (π (loc i))
    have d := a.1.sum_le_tsum (Finset.univ.map lab) (fun q _ => hit_nn π loc p u.1 q)
    rw [Finset.sum_map] at d
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (d.trans a.2)
    split
    next h => exact at_endpoint ha u h
    exact hit_nn π loc p u.1 _
  intro i
  have b := actualEndpointColumnSmall (fun j => ratioEndpoints (lab j)) (fun j => p (lab j)) 2 _
    (fun _ => u.1 _) (fun j => actualRatioEndpointCount (lab j)) e i
  exact b.trans (by norm_num at s ⊢; exact s)

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.at_endpoint
#print axioms XuGap.MayerDerivatives.individual
#print axioms XuGap.MayerDerivatives.budget
