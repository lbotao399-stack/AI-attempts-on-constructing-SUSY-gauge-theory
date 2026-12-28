import LocalBounds.DirectionalTest
import LocalBounds.WordStrong

/-!
A single generator need not label the limiting word. Recover the
two timelike packets from the common local pair and the boost law
of the limiting form, testing only positive energy cutoffs.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)


theorem Compose.opposite_weight {U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H}
    {n : Spatial} {j : ℝ} {V : Point s} (h : pointWeight U n j V) :
    pointWeight U n j (oppositePoint V) := by
  intro e he u v u' v' hu hv
  change conj (V.form v u) = packetWeight j e * conj (V.form v' u')
  rw [h e he v u v' u' hv hu,map_mul,weight_conjugate]

theorem Compose.opposite_block (V : Point s) {e : ℝ} (he : 0 < e) :
    star (V.block e) = (oppositePoint V).block e := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (Point.adjoint_block V (B := oppositePoint V) (fun _ _ => rfl) he).symm

theorem Compose.directional_limit (B : Boosts S)
    (A : Rotations S SU2) (action : ∀ x, m.U x = S.U (-x))
    {n : Spatial} (hn : ‖n‖ = 1) (vacB : ∀ e, 0 < e → B.V n e s.Ω = (s.Ω:H))
    {V : Point s} (q : ℝ → H →L[ℂ] H) (hq : ∀ e, 0 < e → q e = V.block e)
    (shell : ∀ b, ∃ R, shellLocal A (localColumn g pos V b)
      (localColumn g pos (oppositePoint V) b) R)
    {j : ℝ} (wt : pointWeight B.V n j V)
    (f : ℝ → CompactTransfer) {K : ℝ}
    (cost : ∀ᶠ e in lo, (∫ x, ‖inverseKernel (f e).test x‖) ≤ K) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.OddRead SU2 j)
      (fun e => operatorTest m e (f e) (q e)) := by
  obtain ⟨u,rfl⟩ := A.axes n hn
  obtain ⟨b,hs⟩ := exists_short_time (2*1) (by norm_num)
  obtain ⟨R,h⟩ := shell b
  let k (e : ℝ) (x : Momentum) := inverseKernel (f e).test x
  have hk : ∀ᶠ e in lo, Integrable (k e) ∧ (∫ x, ‖k e x‖) ≤ K :=
    cost.mono fun e he => ⟨(inverseKernel (f e).test).integrable,he⟩
  have hc : ∀ᶠ e in lo, Integrable (fun x => conj (k e x)) ∧ (∫ x, ‖conj (k e x)‖) ≤ K := by
    filter_upwards [hk] with e he
    exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp he.1,by simpa only [RCLike.norm_conj] using he.2⟩
  have eq (e : ℝ) (he : e ∈ Ioc (0:ℝ) 1) := test_columns g he.1 (f e) (V.block e)
    (point_block_fixed _ he.1 _) (by rw [opposite_block V he.1];exact point_block_fixed _ he.1 _)
  constructor
  · apply odd_packet_read (axisPacket g pos B A action u V h hs j K k hk)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
    rw [hq e he.1,(eq e he).1,axis_weight_column g B action hn vacB wt he]
    rfl
  · apply odd_packet_read (axisPacket g pos B A action u (oppositePoint V)
      (shellLocal_flip h) hs j K (fun e x => conj (k e x)) hc)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
    rw [hq e he.1,(eq e he).2,opposite_block V he.1,axis_weight_column g B action hn vacB (opposite_weight wt) he]
    rfl

#print axioms XuGap.Compose.opposite_weight
#print axioms XuGap.Compose.opposite_block
#print axioms XuGap.Compose.directional_limit
end XuGap
