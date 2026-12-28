import LocalBounds.PairedTests
import LocalBounds.EightWords

/-!
# The tests for both time limits come from the same four site components

The scalar and the odd contraction carry differentiable test orbits.
For the other two components continuous paths suffice. All continuity
assumptions are on single fields and their matrix coefficients.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def Compose.weakCurve (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : ℝ → Ops D) : Prop :=
  ∃ (F : B →ₗ[ℝ] Ops D) (f : ℝ → B), weakFamily F ∧ Continuous f ∧ ∀ t, F (f t) = A t

def Compose.weakOrbit (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : Ops D) (A : ℝ → Ops D) : Prop :=
  ∃ X : TestOrbit T A B, weakFamily X.field

def Compose.weakSite (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (v : ℂ) (X : ℝ → physicalSite q z w) : Prop :=
  weakOrbit B (generatorField g (coordinates w)) (fun t => (X t).a) ∧
  weakOrbit B (generatorField g (coordinates w)) (fun t => ((X t).center v).s) ∧
  weakCurve B (fun t => (X t).e) ∧ weakCurve B (fun t => (X t).b)

omit [CompleteSpace H] in
theorem Compose.orbit_curve {T : Ops D} {A : ℝ → Ops D} (h : weakOrbit B T A) :
    weakCurve B A := by
  obtain ⟨X,hX⟩ := h
  exact ⟨X.field,X.test,hX,continuous_iff_continuousAt.mpr fun t =>
    (X.smooth t).continuousAt,X.value⟩

theorem Compose.site_curves {X : ℝ → physicalSite q z w} (h : weakSite B v X) (i : Fin 8) :
    weakCurve B (fun t => firstSite v (X t) i) ∧
      weakCurve B (fun t => secondSite v (X t) i) := by
  obtain ⟨ha,hs,he,hb⟩ := h
  have a := orbit_curve ha
  have b := orbit_curve hs
  fin_cases i
  · exact ⟨hb,b⟩
  · exact ⟨b,hb⟩
  · exact ⟨he,a⟩
  · exact ⟨a,he⟩
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩
  · exact ⟨he,b⟩
  · exact ⟨b,he⟩

variable [CompleteSpace B]

theorem Compose.curve_column (s : Sector D) (he : 0 ≤ e) {A : ℝ → Ops D}
    (h : weakCurve B A) :
    Continuous (fun t => s.right he (A t)) ∧ Continuous (fun t => s.rightStar he (A t)) := by
  obtain ⟨F,f,hF,hf,vF⟩ := h
  simp_rw [← vF]
  exact ⟨(column_cont s he hF).comp hf,(column_cont s he (weak_star hF)).comp hf⟩

theorem Compose.smooth_words (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hy : ∀ j, weakSite B v (y j)) (i : Fin 8) (j : ℕ) :
    Continuous fun t => siteBlock v x y e i (Real.exp t) j := by
  let A (t : ℝ) := firstSite v (x j t) i
  let C (t : ℝ) := secondSite v (y j t) i
  have lx : Continuous (fun t => s.rightStar he.le (A (Real.exp t / 2))) :=
    (curve_column s he.le (site_curves (hx j) i).1).2.comp (Real.continuous_exp.div_const 2)
  have ry : Continuous (fun t => s.right he.le (C (-(Real.exp t / 2)))) :=
    (curve_column s he.le (site_curves (hy j) i).2).1.comp (Real.continuous_exp.div_const 2).neg
  simp only [siteBlock,siteWord,cutAt,dif_pos he]
  change Continuous fun t => s.compress he.le (A (Real.exp t / 2) * C (-(Real.exp t / 2)))
  simp_rw [s.product]
  exact (realAdjoint.continuous.comp lx).mul ry

theorem Compose.smooth_pair (he : 0 ≤ e) (d : CompactTransfer)
    {X Y : ℝ → physicalSite q z w} (hx : weakSite B v X) (hy : weakSite B v Y) :
    Nonempty (PairTests X Y v (waveRead m he d) B) := by
  obtain ⟨⟨ax,ha⟩,⟨sx,hs⟩,_⟩ := hx
  obtain ⟨⟨ay,hb⟩,⟨sy,ht⟩,_⟩ := hy
  exact ⟨pairTests m he d v ax ay sx sy ha hb hs ht⟩

#print axioms XuGap.Compose.orbit_curve
#print axioms XuGap.Compose.site_curves
#print axioms XuGap.Compose.curve_column
#print axioms XuGap.Compose.smooth_words
#print axioms XuGap.Compose.smooth_pair
end XuGap
