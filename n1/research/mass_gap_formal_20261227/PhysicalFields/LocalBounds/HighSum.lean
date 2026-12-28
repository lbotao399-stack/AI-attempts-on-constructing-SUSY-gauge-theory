import LocalBounds.HighPoint
import LocalBounds.RadiusOdd

/-!
Expand a high-spin source on a fixed probe into extremal odd point
components. Coefficients may be complex; the adjoint column uses
their conjugates. The physical transfer is common to all components.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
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


omit [CompleteSpace H] in
theorem Compose.high_congr {u w : ℝ → H} (h : Timelike.HighRead SU2 u)
    (eq : u =ᶠ[lo] w) : Timelike.HighRead SU2 w := by
  obtain ⟨k,x,hx,hp⟩ := h
  exact ⟨k,x,eq.symm.trans hx,hp⟩

omit [CompleteSpace H] in
theorem Compose.smul_odd {x : ℝ → H} (c : ℂ) (h : Timelike.OddRead SU2 j x) :
    Timelike.OddRead SU2 j (fun e => c • x e) := by
  simpa only [div_one] using odd_radius le_rfl c h

def Compose.highComponents (F : PointFamily m Λ) (Y : ℝ → H →L[ℂ] H) :=
  ∃ (k : ℕ) (l : Fin k → Λ) (c : Fin k → ℂ),
    (∀ i, F.parity (l i) = true ∧ ∃ (n : Spatial) (d : ℕ), ‖n‖ = 1 ∧ 1 ≤ d ∧
      spinWeight T n ((d:ℝ)+1/2) (F.point (l i))) ∧
    Y =ᶠ[lo] (fun e => ∑ i, c i • (F.point (l i)).block e)

include unit mul strong motion in
theorem Compose.high_components (loc : F.Local g pos t)
    (turn : ∀ k : SU2, turnsFamily F (T k.val))
    {Y : ℝ → H →L[ℂ] H} (h : highComponents T F Y) (hv : v ≠ 0)
    (p : UniformGradient.Probe L) (ρ : ℝ) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.HighRead SU2)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (Y e)) := by
  obtain ⟨k,l,c,hl,hy⟩ := h
  let B (i : Fin k) (e : ℝ) := c i • operatorTest m e (inverseAt hv p ρ e) ((F.point (l i)).block e)
  have a (i : Fin k) : both (physicalProj m Spectral.timelike) s.Ω (Timelike.HighRead SU2) (B i) := by
    obtain ⟨ha,n,d,hn,hd,wt⟩ := hl i
    have h := probe_odd_read g pos T unit mul strong motion loc hn
      (turns_odd T turn ha) wt hv p ρ
    have b := both_smul (P := Timelike.OddRead SU2 ((d:ℝ)+1/2))
      (fun z {_} h => smul_odd z h) (c i) h
    exact ⟨high_of_weight hd b.1,high_of_weight hd b.2⟩
  have b := both_sum (P := Timelike.HighRead SU2) (fun h => sum_high h) a
  have eq : (fun e => operatorTest m e (inverseAt hv p ρ e) (Y e)) =ᶠ[lo] fun e => ∑ i, B i e := by
    filter_upwards [hy] with e he
    rw [he,map_sum]
    simp only [B,map_smul]
  refine ⟨high_congr b.1 ?_,high_congr b.2 ?_⟩
  · filter_upwards [eq] with e he
    exact congrArg (fun A : H →L[ℂ] H => physicalProj m Spectral.timelike (A s.Ω)) he.symm
  · filter_upwards [eq] with e he
    exact congrArg (fun A : H →L[ℂ] H => physicalProj m Spectral.timelike (star A s.Ω)) he.symm

#print axioms XuGap.Compose.high_congr
#print axioms XuGap.Compose.smul_odd
#print axioms XuGap.Compose.high_components
end XuGap
