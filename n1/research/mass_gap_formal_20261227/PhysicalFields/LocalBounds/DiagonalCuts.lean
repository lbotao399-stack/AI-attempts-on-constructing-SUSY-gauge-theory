import LocalBounds.LocalLimits
import LocalBounds.NestedCuts

/-!
# A common polynomial bound for the diagonal approximation

The inner constants may be unbounded as we vary the outer index.
At energies above each such constant, one extra power absorbs it.
Below it one approximation at a larger cut controls all smaller cuts.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

local notation "OpH" => H →L[ℂ] H
variable {R M N : ℝ} {d d' : ℕ} {P Q : ℕ → Ops D} {A B : Ops D}


variable {X : ℝ → H →L[ℂ] H} {Y : ℕ → ℝ → H →L[ℂ] H}
    {K : ℝ} {p : ℕ}

theorem Compose.pick_cut (h : X ∈ localLimits g pos F T n j R d)
    (hK : 0 ≤ K) (bnd : ∀ e, 0 < e → ‖X e‖ ≤ K * (1+e)^p)
    {δ L : ℝ} (hd : 0 < δ) (hL : 0 < L) :
    ∃ A : Ops D, cutGrowth s A (1+K) (max (d+1) p) ∧
      LinePoly F g pos (diamond 0 R) false A ∧
      ∀ e, 0 < e → e ≤ L → ‖cutAt s e A - X e‖ ≤ δ := by
  obtain ⟨W,C,hW,loc,_,lim⟩ := h
  let b := max L C
  have hb : 0 < b := hL.trans_le (le_max_left _ _)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (lim b hb) (min δ 1)
    (lt_min hd zero_lt_one)).exists
  rw [dist_eq_norm] at hi
  have err := fun e he hef => (error_inside lim (e:=e) he (f:=b) hef (W i)).trans hi.le
  refine ⟨W i,⟨by positivity,?_⟩,loc i,
    fun e he hel => (err e he (hel.trans (le_max_left _ _))).trans (min_le_left _ _)⟩
  intro e he
  have one : 1 ≤ 1+e := by linarith
  rcases le_total e b with a|a
  · have small := (err e he a).trans (min_le_right _ _)
    calc
      _ = ‖cutAt s e (W i) - X e + X e‖ := by rw [sub_add_cancel]
      _ ≤ ‖cutAt s e (W i) - X e‖ + ‖X e‖ := norm_add_le _ _
      _ ≤ 1 + K * (1+e)^p := add_le_add small (bnd e he)
      _ ≤ _ := by
        rw [add_mul,one_mul]
        exact add_le_add (one_le_pow₀ one) (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ one (le_max_right _ _)) hK)
  · have hC : C ≤ 1+e := ((le_max_right L C).trans a).trans (by linarith)
    calc
      _ ≤ C * (1+e)^d := (hW i).2 e he
      _ ≤ (1+e) * (1+e)^d := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (1+e)^(d+1) := by rw [pow_succ']
      _ ≤ (1+e)^max (d+1) p := pow_le_pow_right₀ one (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

theorem Compose.diagonal_cuts (seq : ∀ i, Y i ∈ localLimits g pos F T n j R d)
    (hK : 0 ≤ K) (bnd : ∀ i e, 0 < e → ‖Y i e‖ ≤ K * (1+e)^p)
    (lim : ∀ e, 0 < e → Tendsto (fun i => Y i e) atTop (𝓝 (X e))) :
    ∃ P : ℕ → Ops D, wholeBounds s P (1+K) (max (d+1) p) ∧
      (∀ i, LinePoly F g pos (diamond 0 R) false (P i)) ∧
      ∀ e, 0 < e → Tendsto (fun i => cutAt s e (P i)) atTop (𝓝 (X e)) := by
  choose W hW loc err using fun i => pick_cut g pos T (seq i) hK (bnd i)
    (rayFloor_pos i) (L:=(i:ℝ)+1) (by positivity)
  have a : Tendsto rayFloor atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have fin : ∀ e, 0 < e → Tendsto (fun i => cutAt s e (W i)) atTop (𝓝 (X e)) := by
    intro e he
    have diff : Tendsto (fun i => cutAt s e (W i) - Y i e) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop e)] with i hi
      exact err i e he (hi.trans (by linarith))
    simpa only [sub_add_cancel,zero_add] using diff.add (lim e he)
  exact ⟨W,⟨(hW 0).1,fun e he => ⟨(fin e he).cauchySeq,fun i => (hW i).2 e he⟩⟩,loc,fin⟩

#print axioms XuGap.Compose.pick_cut
#print axioms XuGap.Compose.diagonal_cuts
end XuGap
