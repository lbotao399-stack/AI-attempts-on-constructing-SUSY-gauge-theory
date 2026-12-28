import LocalBounds.LocalImages
import LocalBounds.WordPacket
import LocalBounds.SpinOdd

/-!
The odd-column test for separated words lives in the joint spectral
model of the given translations. All rotations are restrictions of
the same spin representation used for the boost law.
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

variable {N : ℕ} {M R : ℝ} {P : ℕ → Ops D}


theorem Compose.shell_local_word (loc : F.Local g pos t) (B : Boosts S)
    (A : Rotations S SU2) (action : ∀ x, m.U x = S.U (-x))
    (motion : ∀ k x v, m.U x (A.V k v) = A.V k (m.U (spinTest k.val x) v))
    (vac : ∀ k, A.V k s.Ω = (s.Ω:H)) (turn : ∀ k, turnsFamily F (A.V k))
    (hw : wholeBounds s P M N) (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (P i))
    (b : ContDiffBump (0:ℝ)) :
    shellLocal A (localColumn g pos (limitPoint m hw) b)
      (localColumn g pos (oppositePoint (limitPoint m hw)) b) (2*(R+b.rOut)) := by
  have bands (k : SU2) : preservesBands s (A.V k) := by
    intro d hd v
    rw [physical_cut g B action hd,rotation_low]
  intro u v x y hxy
  simp only [spatial_motion action]
  have sep : Apart (diamond (merge (0,x)) (R+b.rOut)) (diamond (merge (0,y)) (R+b.rOut)) := by
    apply diamonds_spacelike
    change (R+b.rOut) + (R+b.rOut) + |(0:ℝ)-0| < ‖x-y‖
    rw [sub_zero,abs_zero,add_zero,← two_mul,norm_sub_rev]
    exact hxy
  exact closure_pair g pos loc (diamond_open _ _) (diamond_open _ _) sep
    (local_images g pos (bands u) u (motion u) (vac u) (turn u) _ b hw hp)
    (local_images g pos (bands v) v (motion v) (vac v) (turn v) _ b hw hp)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


include unit mul strong motion in
theorem Compose.spin_word_read (loc : F.Local g pos t) (hn : ‖n‖ = 1)
    (turn : ∀ k : SU2, turnsFamily F (T k.val))
    (hw : wholeBounds s P M N) (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (P i))
    (wt : spinWeight T n j (limitPoint m hw)) (f : ℝ → CompactTransfer)
    {K : ℝ} (cost : ∀ᶠ e in lo, (∫ x, ‖inverseKernel (f e).test x‖) ≤ K) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.OddRead SU2 j)
      (fun e => operatorTest m e (f e) (limUnder atTop (fun i => cutAt s e (P i)))) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  let A := spinRotations action T unit mul strong motion
  exact directional_limit g pos B A action hn
    (fun e _ => spin_vacuum g T mul motion (spinBoost n e))
    _ (fun _ he => limit_point_value m hw he)
    (fun b => ⟨_,shell_local_word g pos loc B A action (fun k => motion k.val)
      (fun k => spin_vacuum g T mul motion k.val) turn hw hp b⟩) wt f cost

#print axioms XuGap.Compose.shell_local_word
#print axioms XuGap.Compose.spin_word_read
end XuGap
