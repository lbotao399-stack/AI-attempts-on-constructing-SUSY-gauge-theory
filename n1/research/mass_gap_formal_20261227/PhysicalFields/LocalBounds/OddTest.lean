import LocalBounds.PointWeight
import LocalBounds.OddRotation
import LocalBounds.Columns

/-!
198 on the actual operator test for a point multiplet. Input the
rotation and boost transformation rules on matrix elements, with
no additional spectral law or patch data.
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


theorem Compose.point_block_fixed (A : Point s) {e : ℝ} (he : 0 < e) (v : H) :
    s.P e (A.block e v) = A.block e v := by
  apply ext_inner_left ℂ
  intro u
  rw [← s.cut.hermitian e he.le,Point.matrix _ he,Point.matrix _ he]
  exact congrArg (fun x => A.form x (s.cut.core he.le v)) (Subtype.ext (s.cut.idem e he.le u))

theorem Compose.odd_test (loc : F.Local g pos t) (B : Boosts S)
    (A : Rotations S SU2) (action : ∀ x, m.U x = S.U (-x))
    (vacB : ∀ e, 0 < e → B.V Timelike.north e s.Ω = (s.Ω:H))
    (vacA : ∀ k, A.V k s.Ω = (s.Ω:H))
    (rot : oddMultiplet F A a) {j : ℝ} (wt : pointWeight B.V Timelike.north j (F.point a))
    (f : ℝ → CompactTransfer) {K : ℝ}
    (cost : ∀ᶠ e in lo, (∫ x, ‖inverseKernel (f e).test x‖) ≤ K) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.OddRead SU2 j)
      (fun e => operatorTest m e (f e) ((F.point a).block e)) := by
  obtain ⟨b,hs⟩ := exists_short_time (2*1) (by norm_num)
  have h := shell_local g pos loc action (multiplet_rotates g pos B action vacA rot b)
  let k (e : ℝ) (x : Momentum) := inverseKernel (f e).test x
  have hk : ∀ᶠ e in lo, Integrable (k e) ∧ (∫ x, ‖k e x‖) ≤ K :=
    cost.mono fun e he => ⟨(inverseKernel (f e).test).integrable,he⟩
  have hc : ∀ᶠ e in lo, Integrable (fun x => conj (k e x)) ∧ (∫ x, ‖conj (k e x)‖) ≤ K := by
    filter_upwards [hk] with e he
    exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp he.1,by simpa only [RCLike.norm_conj] using he.2⟩
  have eq (e : ℝ) (he : e ∈ Ioc (0:ℝ) 1) := test_columns g he.1 (f e) ((F.point a).block e)
    (point_block_fixed _ he.1 _) (by rw [dual_block F a he.1];exact point_block_fixed _ he.1 _)
  constructor
  · apply odd_packet_read (oddPacket g pos B action A (F.point a) h one_pos hs j K k hk)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
    rw [(eq e he).1,weight_column g B action vacB wt he]
  · apply odd_packet_read (oddPacket g pos B action A (F.point (F.dual a))
      (shellLocal_flip h) one_pos hs j K (fun e x => conj (k e x)) hc)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
    rw [(eq e he).2,dual_block F a he.1,weight_column g B action vacB (dual_weight wt) he]

#print axioms XuGap.Compose.point_block_fixed
#print axioms XuGap.Compose.odd_test
end XuGap
