import Su2Spatial.Common

/-! A local test is a finite ordered polynomial on signed integer lifts.
Borel boundedness is imposed box by box. A bound uniform along a
fixed-period history is a conclusion. Gauge invariance is imposed on
the polynomial as a whole, after summation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}

def localWord (c : BoxScalar) (x : Fin k → CoverSlot) : BoxTest :=
  fun r => insertion r (c r) (fun _ j => boxRow r.geometry.n (x j))

inductive localTest (b : ℕ) : BoxTest → Prop where
  | word {k : ℕ} (c : BoxScalar) (x : Fin k → CoverSlot) (hc : cylinder b c)
      (hb : boundedBorel c) (hx : ∀ i, inCube b (x i).1) : localTest b (localWord c x)
  | zero : localTest b 0
  | add {P Q} : localTest b P → localTest b Q → localTest b (P + Q)

def physicalLocal (b : ℕ) (P : BoxTest) : Prop :=
  localTest b P ∧ ∀ r, invariantSource r (P r)

def spatialRead (r : ℕ → FixedRegulator) (m : ℝ) (P : BoxTest) : ℂ :=
  limUnder atTop (fun n => testIntegral (r n) m (P (r n)) Set.univ)

def spatialPair (r : ℕ → FixedRegulator) (m : ℝ) (P Q : BoxTest) : ℂ :=
  spatialRead r m (fun s => reflected s (P s) * Q s)

theorem boundedBorel.const (z : ℂ) : boundedBorel (fun _ _ => z) :=
  fun _ => ⟨measurable_const,‖z‖,fun _ => le_rfl⟩

theorem boundedBorel.mul (ha : boundedBorel a) (hc : boundedBorel c) :
    boundedBorel (a*c) := by
  intro r
  obtain ⟨hm,M,hM⟩ := ha r
  obtain ⟨hn,N,hN⟩ := hc r
  refine ⟨hm.mul hn,M*N,?_⟩
  intro U
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul (hM U) (hN U) (norm_nonneg _) ((norm_nonneg _).trans (hM U))

theorem localTest.box (h : localTest b P) : boxTest b P := by
  induction h with
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | word c x hc _ hx =>
    exact .word c (fun i r _ => boxRow r.geometry.n (x i)) hc (fun i => .basis _ (hx i))

theorem localTest.finite (h : localTest b P) (r : FixedRegulator) (m : ℝ) :
    finiteTest r m (P r) := by
  induction h with
  | zero => exact ⟨0,.zero⟩
  | add _ _ h g => exact .add h g
  | word c x hc hb hx =>
    obtain ⟨hm,M,hM⟩ := hb r
    exact ⟨_,.word (c r) (fun _ i => boxRow r.geometry.n (x i)) |M| (fun _ => 1)
      hm measurable_const (abs_nonneg _) (fun _ => zero_le_one)
      (fun U _ => (hM U).trans (le_abs_self _)) (fun _ _ _ => (basis_length _ _).le)⟩

theorem commonWords.cauchy {r : ℕ → FixedRegulator} {m : ℝ} (hr : commonWords r m)
    (h : localTest b P) : CauchySeq (fun n => testIntegral (r n) m (P (r n)) Set.univ) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,testIntegral,testDensity,map_zero,mul_zero,zero_div,integral_zero]
    exact cauchySeq_const _
  | word c x hc hb _ => exact hr b _ x c hc hb
  | add h g hu hv =>
    simp only [Pi.add_apply,fun n => test_add m Set.univ (h.finite (r n) m) (g.finite (r n) m)]
    exact hu.add hv

theorem commonWords.converges {r : ℕ → FixedRegulator} {m : ℝ} (hr : commonWords r m)
    (h : localTest b P) :
    Tendsto (fun n => testIntegral (r n) m (P (r n)) Set.univ) atTop (𝓝 (spatialRead r m P)) :=
  (hr.cauchy h).tendsto_limUnder

end Thermal.Su2Construction
end
