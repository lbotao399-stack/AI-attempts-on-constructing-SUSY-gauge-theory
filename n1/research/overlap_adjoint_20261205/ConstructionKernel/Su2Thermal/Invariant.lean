import Su2Thermal.Chart

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/InvariantData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open SeaRoots

def gaugeRow {n : Shape} (g : Frames n) : Test (Slot n) →ₗ[ℂ] Test (Slot n) :=
  Matrix.vecMulLinear (star (frame g))

def invariantSource (r : FixedRegulator) (P : SourcePolynomial r) :=
  ∀ (g : Frames r.geometry.n) (U : r.gaugeConfig), gaugeDensity r.beta U ≠ 0 →
    P (SeaRoots.gauge g U) = ExteriorAlgebra.map (gaugeRow g) (P U)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/InvariantRow.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
open SeaRoots ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1WilsonFrameU01

theorem gauge_row_color (g : Frames n) (v : Test (Slot n)) (i : Slot n) :
    gaugeRow g v i = ∑ c : Fin 3, adMatrix (g i.1) i.2.2 c * v (i.1,i.2.1,c) := by
  rw [gaugeRow,Matrix.vecMulLinear_apply,← Matrix.mulVec_transpose,frame_transpose]
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i.2.1 (Finset.mem_univ _)]
    · simp [frame,blockShift,fiberColor,Matrix.one_apply]
    · intro j _ hj
      simp [frame,blockShift,fiberColor,Matrix.one_apply,Ne.symm hj]
  · intro x _ hx
    simp [frame,blockShift,hx]

theorem move_row_gauge (g : Frames n) (τ : Move n) (v : Test (Slot n)) :
    τ.row (gaugeRow (g ∘ τ.site) v) = gaugeRow g (τ.row v) := by
  funext j
  obtain ⟨i,rfl⟩ := τ.slot.surjective j
  rw [τ.row_at,gauge_row_color,gauge_row_color,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((τ.slot i).1,(τ.slot i).2.1,b) = τ.slot (i.1,i.2.1,b) := rfl
  rw [e,τ.row_at,mul_assoc]
  rfl

theorem mirror_row_gauge (g : Frames n) (v : Test (Slot n)) :
    mirrorRow n (gaugeRow (g ∘ rsite 3) v) = gaugeRow g (mirrorRow n v) := by
  funext j
  obtain ⟨i,rfl⟩ := (mirrorEquiv n).surjective j
  change mirrorRow n (gaugeRow (g ∘ rsite 3) v) (mirrorSlot i) =
    gaugeRow g (mirrorRow n v) (mirrorSlot i)
  rw [mirror_at,gauge_row_color,gauge_row_color,star_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((mirrorSlot i).1,(mirrorSlot i).2.1,b) = mirrorSlot (i.1,i.2.1,b) := rfl
  rw [e,mirror_at,star_mul',mul_assoc,show star (adMatrix ((g ∘ rsite 3) i.1) i.2.2 b) =
    adMatrix ((g ∘ rsite 3) i.1) i.2.2 b from Complex.conj_ofReal _]
  rfl

theorem move_cfg_gauge (g : Frames n) (τ : Move n) (U : Config n) :
    τ.cfg (SeaRoots.gauge g U) = SeaRoots.gauge (g ∘ τ.site) (τ.cfg U) := by
  funext l
  simp only [Move.cfg,SeaRoots.gauge,Function.comp_apply,τ.step]

theorem mirror_cfg_gauge (g : Frames n) (U : Config n) :
    rcfg 3 (SeaRoots.gauge g U) = SeaRoots.gauge (g ∘ rsite 3) (rcfg 3 U) := by
  funext l
  rcases l with ⟨x,d⟩
  by_cases hd : d = 3
  · subst d
    simp only [rcfg_self,SeaRoots.gauge,Function.comp_apply,mul_inv_rev,inv_inv,
      Torus.advance_retreat,rsite_step_self,mul_assoc]
  · simp only [rcfg_other hd,SeaRoots.gauge,Function.comp_apply,rsite_step hd]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/InvariantAlgebra.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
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
    simp only [Algebra.algebraMap_eq_smul_one,map_smulₛₗ,map_one,XuGap.Su2Construction.AntiLift.one,RingHom.id_apply]
  | ι u =>
    change (liftReverse (mirrorRow n)).action (ExteriorAlgebra.map (gaugeRow (g ∘ rsite 3)) (gen u)) =
      ExteriorAlgebra.map (gaugeRow g) ((liftReverse (mirrorRow n)).action (gen u))
    have h (f : Test (Slot n) →ₗ[ℂ] Test (Slot n)) (v : Test (Slot n)) :
        ExteriorAlgebra.map f (gen v) = gen (f v) := ExteriorAlgebra.map_apply_ι f v
    rw [h,XuGap.Su2Construction.AntiLift.letter,XuGap.Su2Construction.AntiLift.letter,h,mirror_row_gauge]
  | mul _ _ ha hb => rw [map_mul,XuGap.Su2Construction.AntiLift.mul,XuGap.Su2Construction.AntiLift.mul,map_mul,ha,hb]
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

end Thermal.Su2Construction
end
end
