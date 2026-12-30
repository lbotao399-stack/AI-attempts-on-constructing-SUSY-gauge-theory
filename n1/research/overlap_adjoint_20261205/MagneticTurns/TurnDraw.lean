import TurnSite
import TurnSquare
import TurnRows

/-!
# Prevailing noise on the actual density before the next layer
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
attribute [local instance] Choices.finite
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {f : ι → Fields n} {g : κ → Fields n}

def Draw.raw (d : Draw m n) :=
  ∀ t U V, d.input t (U,V) = U

theorem Draw.identity_raw (P : Choices m n) (y : ℝ) (h : 0 ≤ y) :
    (Draw.identity P y h).raw := fun _ _ _ => rfl

variable [NeZero m] [NeZero n] {d : Draw m n} {D : Layer m n} {X : Density m}
variable {U : Config n} {v : SU2}

theorem Draw.turn_sum (side : 1 < n) (raw : d.raw) (h : ∀ V, spinRows (D.S V))
    {ρ : ℝ} (reach : ∀ V, inRange (D.S V) ρ)
    (p : ∀ V, pairCone (X.v V)) (a : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (cost : 8*d.y*(1-c) ≤ Real.log 2) (x : Site n) (V : Config m)
    (hf : plusFamily f) (hg : plusFamily g)
    (M A B : Matrix (Fin 3) ι ℂ) (same : Aᴴ*A = Bᴴ*B) :
    sumProbe (mixColumns A f) g (d.sum D X V U) / 2 ≤
      sumProbe (mixColumns M f) g (d.sum D X V U) +
      sumProbe (mixColumns (M+A) f) g (d.sum D X V (spinSite x v U)) +
      sumProbe (mixColumns (M+B) f) g (d.sum D X V (spinSite x v⁻¹ U)) := by
  simp only [Draw.sum,map_sum,map_smul,smul_eq_mul,raw _ _ _,←sum_add_distrib,Finset.sum_div]
  refine sum_le_sum fun t _ => ?_
  rw [show ∀ l r : ℝ, l*r/2 = l/2*r from fun _ _ => by ring]
  have w : pairCone (D.act V (X.v V)) := by
    intro u w hu hw
    change 0 ≤ pairProbe u w (D.act V (X.v V))
    rw [pairProbe.pull V (h V) u w hu hw]
    exact p V _ _ ((reach V).plus hu) ((reach V).plus hw)
  exact turn_both w hf hg (d.mass_pos t V U)
    (d.mass_pos t V _) (d.mass_pos t V _) (spinSite.mass side a q d cost U x V t) M A B same

theorem Draw.turn (side : 1 < n) (raw : d.raw) (h : ∀ V, spinRows (D.S V))
    {ρ : ℝ} (reach : ∀ V, inRange (D.S V) ρ)
    (p : ∀ V, pairCone (X.v V)) (a : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (cost : 8*d.y*(1-c) ≤ Real.log 2) (x : Site n)
    (hf : plusFamily f) (hg : plusFamily g)
    (M A B : Matrix (Fin 3) ι ℂ) (same : Aᴴ*A = Bᴴ*B) :
    sumProbe (mixColumns A f) g ((d.forward D X).v U) / 2 ≤
      sumProbe (mixColumns M f) g ((d.forward D X).v U) +
      sumProbe (mixColumns (M+A) f) g ((d.forward D X).v (spinSite x v U)) +
      sumProbe (mixColumns (M+B) f) g ((d.forward D X).v (spinSite x v⁻¹ U)) := by
  have i (R : Matrix (Fin 3) ι ℂ) (W : Config n) :=
    (sumProbe (mixColumns R f) g).integrable_comp (d.at_held D X W)
  simp only [Draw.forward]
  rw [←(sumProbe _ _).integral_comp_comm (d.at_held D X U),
      ←(sumProbe _ _).integral_comp_comm (d.at_held D X U),
      ←(sumProbe _ _).integral_comp_comm (d.at_held D X (spinSite x v U)),
      ←(sumProbe _ _).integral_comp_comm (d.at_held D X (spinSite x v⁻¹ U)),
      ←integral_div,←integral_add (i _ _) (i _ _)]
  have j := (i M U).add (i (M+A) (spinSite x v U))
  simp only [Pi.add_def] at j
  rw [←integral_add j (i _ _)]
  exact integral_mono ((i _ _).div_const 2) (((i _ _).add (i _ _)).add (i _ _))
    fun V => Draw.turn_sum side raw h reach p a q cost x V hf hg M A B same

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.identity_raw
#print axioms XuGap.MagneticGrid.Centered.Draw.turn_sum
#print axioms XuGap.MagneticGrid.Centered.Draw.turn

/-!
# Admissible spectators outside the chosen set of sites
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : Set (Site n)}

def still [NeZero n] (F : Set (Site n)) (g : Config n → κ → Fields n) : Prop :=
  ∀ x ∈ F, ∀ (v : SU2) (U : Config n) (f : Fin 3 → Fields n) (a : State n),
    sumProbe f (g (spinSite x v U)) a = sumProbe f (g U) a

theorem still.fixed [NeZero n] (F : Set (Site n)) (g : κ → Fields n) :
    still F (fun _ => g) := by intro _ _ _ _ _ _; rfl

omit [Fintype ι] in
theorem siteFrame.off (x : Site n) (v : SU2) (A : Matrix ι (Slot n) ℂ)
    (i : ι) (l : Slot n) (h : l.1 ≠ x) :
    (A * siteFrame (atSite x v)⁻¹) i l = A i l := by
  rcases l with ⟨y,j,k⟩
  change y ≠ x at h
  simp [siteFrame.right,atSite,h,adjoint_one,Matrix.one_apply,mul_ite]

omit [Fintype ι] in
theorem siteFrame.vanish (x : Site n) (v : SU2) (A : Matrix ι (Slot n) ℂ)
    (h : x ∉ G) :
    mixColumns (A * siteFrame (atSite x v)⁻¹) (regionSlots G) =
      mixColumns A (regionSlots G) := by
  funext i
  unfold mixColumns
  refine sum_congr rfl fun l _ => ?_
  by_cases e : l.1 = x
  · simp [regionSlots,e,h]
  rw [siteFrame.off x v A i l e]

theorem still.rows [NeZero n] [NeZero m] (z : ℝ) {F G : Set (Site (n*m))}
    (fg : Disjoint F G) :
    still F (fun U => mixColumns (smoothRows n m z U) (regionSlots G)) := by
  intro x hx v U f a
  dsimp only
  rw [sumProbe.swap,spinSite,smooth_move,siteFrame.vanish _ _ _ (Set.disjoint_left.mp fg hx),
    sumProbe.unitary _ _ _ _ (siteFrame.gram _),sumProbe.swap]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.still.fixed
#print axioms XuGap.MagneticGrid.Centered.siteFrame.off
#print axioms XuGap.MagneticGrid.Centered.siteFrame.vanish
#print axioms XuGap.MagneticGrid.Centered.still.rows

/-!
# Integrability of all moving finite column probes against the original density
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)

theorem response.int (X : Density n) {f g : Config n → Fields n}
    (h : Continuous f) (j : Continuous g) :
    Integrable (fun U => response (plusKet n) (X.v U) (f U) (g U)) (linkMeasure n) := by
  have hm := cross_meas (plusKet n) X.meas h.stronglyMeasurable h.stronglyMeasurable
    j.stronglyMeasurable
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨D,d⟩ := isCompact_univ.exists_bound_of_continuousOn j.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (b 1 (Set.mem_univ _))
  have hd : 0 ≤ D := (norm_nonneg _).trans (d 1 (Set.mem_univ _))
  refine (((((X.int.norm.const_mul D).const_mul D).const_mul C).const_mul C).const_mul
    ‖plusKet n‖).mono' hm.aestronglyMeasurable (Eventually.of_forall fun U => ?_)
  refine (cross_norm (plusKet n) _ (f U) (f U) (g U)).trans ?_
  have h₁ := b U (Set.mem_univ U)
  have h₂ := d U (Set.mem_univ U)
  gcongr

theorem sumProbe.int (X : Density n) {f : Config n → ι → Fields n} {g : Config n → κ → Fields n}
    (h : ∀ i, Continuous (fun U => f U i)) (j : ∀ i, Continuous (fun U => g U i)) :
    Integrable (fun U => sumProbe (f U) (g U) (X.v U)) (linkMeasure n) := by
  simp_rw [sumProbe.eval]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ =>
    response.int X (h i) (j k)

omit [Fintype κ] in
theorem mixColumns.cont {M : Config n → Matrix κ ι ℂ}
    (c : ∀ i j, Continuous (fun U => M U i j)) (f : ι → Fields n) (i : κ) :
    Continuous (fun U => mixColumns (M U) f i) :=
  continuous_finset_sum _ fun j _ => (c i j).star.smul continuous_const

theorem spinSite.preserving [NeZero n] (x : Site n) (v : SU2) :
    MeasurePreserving (spinSite x v) (linkMeasure n) (linkMeasure n) := by
  letI : Measure.IsMulRightInvariant gaugeHaar := gaugeHaar_right
  unfold spinSite moveLinks linkMeasure
  exact (measurePreserving_mul_right _ _).comp (measurePreserving_mul_left _ _)

theorem integral_turn [NeZero n] (x : Site n) (v : SU2) {f b : Config n → ℝ}
    (hf : Integrable f (linkMeasure n)) (hb : Integrable b (linkMeasure n))
    (h : ∀ U, b U / 2 ≤ f U + f (spinSite x v U) + f (spinSite x v⁻¹ U)) :
    (∫ U, b U ∂linkMeasure n) / 2 ≤ 3 * ∫ U, f U ∂linkMeasure n := by
  have i (w : SU2) : Integrable (fun U => f (spinSite x w U)) (linkMeasure n) :=
    ((spinSite.preserving x w).integrable_comp hf.aestronglyMeasurable).mpr hf
  have j : Integrable (fun U => f U + f (spinSite x v U)) (linkMeasure n) := hf.add (i v)
  have r := integral_mono (hb.div_const 2) (show
    Integrable (fun U => f U + f (spinSite x v U) + f (spinSite x v⁻¹ U)) (linkMeasure n)
    from j.add (i v⁻¹)) h
  rw [integral_div, integral_add j (i _),integral_add hf (i _),
    spinSite.integral,spinSite.integral] at r
  linarith only [r]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.response.int
#print axioms XuGap.MagneticGrid.Centered.sumProbe.int
#print axioms XuGap.MagneticGrid.Centered.mixColumns.cont
#print axioms XuGap.MagneticGrid.Centered.spinSite.preserving
#print axioms XuGap.MagneticGrid.Centered.integral_turn
