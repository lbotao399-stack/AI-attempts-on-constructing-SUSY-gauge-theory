import Su2Construction.InvariantRow
import Su2Construction.Gauge
import Su2Construction.ChartNorm

/-! The invariant algebra is stable under all the operations on
temporal tests, including the change of chart in either direction. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

open SeaRoots ActualU1BlockShiftU01 ActualU1WilsonFrameU01

theorem move_gauge_poly (g : Frames n) (τ : Move n) (p : Bra (Slot n)) :
    ExteriorAlgebra.map τ.row (ExteriorAlgebra.map (gaugeRow (g ∘ τ.site)) p) =
      ExteriorAlgebra.map (gaugeRow g) (ExteriorAlgebra.map τ.row p) := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι => simp only [ExteriorAlgebra.map_apply_ι,move_row_gauge]
  | mul _ _ ha hb => rw [map_mul,map_mul,map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem mirror_gauge_poly (g : Frames n) (p : Bra (Slot n)) :
    (liftReverse (mirrorRow n)).action (ExteriorAlgebra.map (gaugeRow (g ∘ rsite 3)) p) =
      ExteriorAlgebra.map (gaugeRow g) ((liftReverse (mirrorRow n)).action p) := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smulₛₗ,map_one,AntiLift.one,RingHom.id_apply]
  | ι u =>
    change (liftReverse (mirrorRow n)).action (ExteriorAlgebra.map (gaugeRow (g ∘ rsite 3)) (gen u)) =
      ExteriorAlgebra.map (gaugeRow g) ((liftReverse (mirrorRow n)).action (gen u))
    have h (f : Test (Slot n) →ₗ[ℂ] Test (Slot n)) (v : Test (Slot n)) :
        ExteriorAlgebra.map f (gen v) = gen (f v) := ExteriorAlgebra.map_apply_ι f v
    rw [h,AntiLift.letter,AntiLift.letter,h,mirror_row_gauge]
  | mul _ _ ha hb => rw [map_mul,AntiLift.mul,AntiLift.mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem invariantSource.move (h : invariantSource r P) (τ : Move r.geometry.n) :
    invariantSource r (moveSource r τ P) := by
  intro g U hu
  rw [moveSource,moveSource,move_cfg_gauge,h _ _ (by rw [τ.density_cfg]; exact hu),move_gauge_poly]

theorem invariantSource.mirror (h : invariantSource r P) :
    invariantSource r (mirrorSource r P) := by
  intro g U hu
  rw [mirrorSource,mirrorSource,mirror_cfg_gauge,h _ _ (by rw [density_rcfg]; exact hu),
    mirror_gauge_poly]

theorem invariantSource.reflect (h : invariantSource r P) :
    invariantSource r (reflected r P) := h.mirror.move (timeMove 1)

theorem invariantSource.mul (h : invariantSource r P) (a : invariantSource r Q) :
    invariantSource r (P*Q) := by
  intro g U hu
  simp only [Pi.mul_apply,h g U hu,a g U hu,map_mul]

theorem invariantSource.add (h : invariantSource r P) (a : invariantSource r Q) :
    invariantSource r (P+Q) := by
  intro g U hu
  simp only [Pi.add_apply,h g U hu,a g U hu,map_add]

theorem invariantSource.smul (h : invariantSource r P) (z : ℂ) :
    invariantSource r (z • P) := by
  intro g U hu
  simp only [Pi.smul_apply,h g U hu,map_smul]

theorem invariant_density_test (m : ℝ) (h : invariantSource r P)
    (g : Frames r.geometry.n) (U : r.gaugeConfig) :
    testDensity r m P (SeaRoots.gauge g U) = testDensity r m P U := by
  rw [testDensity,testDensity,invariant_density]
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha]
  rw [h _ U ha]
  congr 1
  refine blade_span (P U) (fun p => fieldKet (SeaRoots.gauge g U) m
      (ExteriorAlgebra.map (gaugeRow g) p) = fieldKet U m p) ?_ ?_ ?_
  · intro k f
    rw [lift_blade,field_read,field_read]
    exact gauge_word r m g U ha f
  · intro z p hp
    rw [map_smul,map_smul,map_smul,hp]
  · intro p q hp hq
    rw [map_add,map_add,map_add,hp,hq]

theorem contact_gauge (r : FixedRegulator) (g : Frames r.geometry.n) (u v : Test r.slots) :
    contactForm r.geometry.n (gaugeRow g u) (gaugeRow g v) = contactForm r.geometry.n u v := by
  have ha : gaugeDensity r.beta (1:r.gaugeConfig) ≠ 0 :=
    (ActualU2GaugeMass.identity_gauge_positive _).ne'
  have hb : gaugeDensity r.beta (SeaRoots.gauge g 1) ≠ 0 := by rw [invariant_density]; exact ha
  have h := gauge_word r 1 g 1 ha ![u,v]
  have hw : (fun j : Fin 2 => (![u,v] j) ᵥ* star (frame g)) = ![gaugeRow g u,gaugeRow g v] := by
    funext j
    fin_cases j <;> rfl
  rw [hw,contact_field _ _ _ r.geometry.even hb,contact_field _ _ _ r.geometry.even ha] at h
  exact h

open CliffordAlgebra

theorem delete_gauge (r : FixedRegulator) (g : Frames r.geometry.n) (u : Test r.slots)
    (p : Bra r.slots) :
    ExteriorAlgebra.map (gaugeRow g) (contractLeft (contactForm r.geometry.n u) p) =
      contractLeft (contactForm r.geometry.n (gaugeRow g u)) (ExteriorAlgebra.map (gaugeRow g) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,AlgHom.commutes,contractLeft_algebraMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,ha,map_mul]
    rw [show ExteriorAlgebra.map (gaugeRow g) (ι _ t) = ι _ (gaugeRow g t)
      from ExteriorAlgebra.map_apply_ι (gaugeRow g) t,contractLeft_ι_mul,contact_gauge r g]

theorem wick_gauge (r : FixedRegulator) (g : Frames r.geometry.n) (z : ℂ) (p : Bra r.slots) :
    ExteriorAlgebra.map (gaugeRow g) (wick r.geometry.n z p) =
      wick r.geometry.n z (ExteriorAlgebra.map (gaugeRow g) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c => simp only [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    change ExteriorAlgebra.map (gaugeRow g) (wick r.geometry.n z (gen t * a)) =
      wick r.geometry.n z (ExteriorAlgebra.map (gaugeRow g) (gen t * a))
    rw [wick_left,map_sub,map_mul,map_smul,delete_gauge r g,ha,map_mul,
      show ExteriorAlgebra.map (gaugeRow g) (gen t) = gen (gaugeRow g t)
        from ExteriorAlgebra.map_apply_ι _ _,wick_left]

theorem invariantSource.wick (h : invariantSource r P) (z : ℂ) :
    invariantSource r (chart r z P) := by
  intro g U hu
  rw [chart,chart,h g U hu,wick_gauge r]

theorem invariantSource.product (h : invariantSource r P) (a : invariantSource r Q) :
    invariantSource r (composeChart r P Q) := ((h.wick 1).mul (a.wick 1)).wick (-1)

end XuGap.Su2Construction
end
