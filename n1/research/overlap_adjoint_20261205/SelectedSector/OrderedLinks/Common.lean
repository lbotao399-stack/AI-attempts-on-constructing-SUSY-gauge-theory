import OrderedLinks.Assemble
import PhysicalBlocks.Selected

/-! Each chart is based at one projected initial endpoint. After exact substitution the bounds apply to a single precision matrix and source, including all principal restrictions and midpoint windows. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau tau_nn tau_one linkCost)
open HeldChart (link logarithm left speed)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N P : ℕ} [NeZero m] {t D W : ℝ}
    {x : Site m} {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))} {V : Config m}
variable (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W)
    (bounds : ∀ A ∈ L, ∀ e, ‖A e‖ ≤ W * tau P o e.1)

open ColumnWeights (project)
open PhysicalWindows (Coordinate distance)
variable {l : ℕ} [NeZero l] {ρ μ M B T : ℝ}
    {R : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {U : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : Config m → Coordinate (l*m) → ℝ}

def Actual (l m N P : ℕ) [NeZero l] [NeZero m] (o : ActualNativeFaceSelectorBall851.Site m)
    (t D ρ μ M B T : ℝ) (U : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (j : E → Coordinate (l*m) → ℝ) : Prop :=
  ∃ R, Realizes N t D (fun i => tau P o (project i)) (distance l m (AxialCopies.center l))
    ρ μ M B T R U j

theorem results {Y : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : E → Coordinate (l*m) → ℝ} (u : Actual l m N P o t D ρ μ M B T Y a) :
    PhysicalBlocks.Results l m N P o (0:E) t D ρ μ M B T Y a := by
  obtain ⟨_,_,_,h,g,pos,p⟩ := u
  exact PhysicalBlocks.physical p h g pos

theorem log_mono {i j : ℕ} (h : i ≤ j) : logCost N i ≤ logCost N j := by
  have a := zero_le_one.trans (log_bound N).choose_spec.1
  have b := zero_le_one.trans FrozenLog.up_le
  have c : 0 ≤ linkCost N := by linarith [LocalRows.link_large N]
  unfold logCost motionCost
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (mul_nonneg b c)) (by norm_num)) (by positivity)

include ht lt hw bounds in
theorem fixed_rate (N : ℕ) (x : Site m) :
    speed N (0:E) 1 (logCost N (max N L.length) * W * tau P o x) (change (P*N) x L t) := by
  have q := pullback ht lt hw bounds N x
  have a := mul_nonneg (mul_nonneg (log_nn N L.length) hw) (tau_nn (P := P) (o := o) (z := x))
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (log_mono (N := N) (le_max_right N L.length)) hw)
    (tau_nn (P := P) (o := o) (z := x))
  exact ⟨q.1,fun i lo hi => (q.2 i lo hi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b _) zero_le_one)⟩

include ht lt hw bounds in
theorem common (charts : ∀ x : Site m,
    let C := left (directions (P*N) x) V t
    Realizes N t D (fun i => tau (P*N) (anchor x) (project i))
      (distance l m (AxialCopies.center l)) ρ μ M B T R (U ∘ C) (j ∘ C)) :
    Actual l m N P o t (rate N D (logCost N (max N L.length) * W)) ρ μ M B T
      (U ∘ ordered L V t) (j ∘ ordered L V t) := by
  have vel := fixed_rate ht lt hw bounds N
  have supply : Family N t D (fun x i => tau (P*N) (anchor x) (project i))
      (distance l m (AxialCopies.center l)) ρ μ M B T R
      (fun x => change (P*N) x L t) (U ∘ ordered L V t) (j ∘ ordered L V t) := by
    intro x
    obtain ⟨Y,a,h,g,pos,p⟩ := charts x
    have u := (vel x).1.continuous.tendsto (0:E)
    rw [zero] at u
    have e := realization (P := P*N) (x := x) (L := L) (V := V) ht
    exact ⟨Y,a,(h.comp_tendsto u).trans (e.fun_comp U),
      (g.comp_tendsto u).trans (e.fun_comp j),pos,p⟩
  refine ⟨R,?_⟩
  exact assemble supply vel (fun _ => zero)
    (mul_nonneg (log_nn _ _) hw) (fun _ => tau_one) (project (l := l))
    (fun i => at_center _ _) (0 : Site m)

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.Actual
#print axioms XuGap.OrderedLinks.results
#print axioms XuGap.OrderedLinks.log_mono
#print axioms XuGap.OrderedLinks.fixed_rate
#print axioms XuGap.OrderedLinks.common
