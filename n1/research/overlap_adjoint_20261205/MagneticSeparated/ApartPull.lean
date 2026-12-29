import ApartPrice

/-!
# Four independent real rows and an arbitrary complex phase through the exterior map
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

abbrev roots (n : ℕ) := Fin 4 → RootColor n → ℝ

def pullSlots (A : Matrix (Slot m) (Slot n) ℂ) (p : roots m) : roots n :=
  fun i => carry A (p i)

def fourPhase (p : roots n) (c : ℂ) (x : State n) : ℝ :=
  (c * splitRead (plusKet n) x (waveField (p 0) 0) (waveField (p 1) 0)
    (waveField (p 2) 0) (waveField (p 3) 0)).re

def phaseFunctional (p : roots n) (c : ℂ) : State n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fourPhase p c
    map_add' := fun x y => by
      simp only [fourPhase,splitRead,between,map_add,inner_add_right,mul_add,Complex.add_re]
    map_smul' := fun r x => by
      simp only [fourPhase,splitRead,between,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,
        inner_smul_right,RingHom.id_apply,smul_eq_mul]
      rw [mul_left_comm]; exact Complex.re_ofReal_mul _ _ }

theorem wave_mixed (p q : RootColor n → ℝ) (x : State n) :
    insertField (waveField p 0) (insertField (gridJ physicalJ (waveField q 0)) x) =
    -waveX p 1 (waveX q 0 x) := by
  rw [wave_partner,wave_insert,wave_insert]
  have h (i : RootColor n) (v : State n) :
      X (i.1,1,i.2) v = -insertField (fieldUnit i 0) v := by
    change insertField (-fieldUnit i 0) v = _
    rw [←neg_one_smul ℂ,insert_scale,neg_one_smul]
  have r (i : RootColor n) (v : State n) :
      X (i.1,0,i.2) v = insertField (fieldUnit i 1) v := rfl
  simp only [waveX,h,r,smul_neg,Finset.sum_neg_distrib,neg_neg]

theorem fourPhase.pull [NeZero n] [NeZero m] (D : Layer n m) (U : Config n)
    (e : spinRows (D.S U)) (p : roots m) (c : ℂ) (x : State n) :
    fourPhase p c (D.act U x) = fourPhase (pullSlots (D.S U) p) c x := by
  simp only [fourPhase,splitRead,between,wave_mixed,wave_pull D U e,←map_neg,
    D.vacuum,pullSlots]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.wave_mixed
#print axioms XuGap.MagneticGrid.Centered.fourPhase.pull

/-!
# A constant shift before truncation preserves the signed information under the bond kernels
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

def shiftedReading (p : roots n) (c : ℂ) (b : ℝ) (x : State n) :=
  ENNReal.ofReal (fourPhase p c x + b)

def Paths.tilted (H : Paths n m) (Z : Chain n m) (x : Density n) (y : Density m) :=
  ∀ (p : roots m) (c : ℂ) (b : ℝ) (V : Config m),
  shiftedReading p c (b * Z.out (fun _ => 1) V) (y.v V) ≤
    H.take V (fun z => shiftedReading (fun i => H.back V z (p i)) c b (x.v (H.source V z)))

theorem Paths.tilted.step [NeZero m] [NeZero k] {H : Paths n m} {Z : Chain n m}
    {x : Density n} {y : Density m} (a : H.tilted Z x y) (d : Draw m k) (D : Layer m k)
    (e : ∀ U, spinRows (D.S U)) :
    (H.join d D).tilted (Z.step d.bond) x (d.forward D y) := by
  intro p c b V
  rw [Chain.out,Bond.out]
  let f : Config n → ℝ := fun _ => 1
  change ENNReal.ofReal (phaseFunctional p c (∫ U, d.sum D y U V ∂linkMeasure m) +
    b * (∫ U, Z.out f U * d.bond.read U V ∂linkMeasure m)) ≤ _
  have t := d.at_held D y V
  have u : Integrable (fun U => Z.out f U * d.bond.read U V) (linkMeasure m) := d.P.held_int d.hy
    (chain_integral Z f measurable_const (integrable_const (1:ℝ))).2.1 V
  have v := (phaseFunctional p c).integrable_comp t
  rw [←(phaseFunctional p c).integral_comp_comm t,←integral_const_mul,
      ←integral_add v (u.const_mul b)]
  refine (real_int_le (v.add (u.const_mul b))).trans (lintegral_mono fun U => ?_)
  change ENNReal.ofReal (phaseFunctional p c (d.sum D y U V) +
    b * (Z.out f U * ∑ j, d.mass j U V)) ≤ ∑ j, _
  simp only [Draw.sum,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (real_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  let R := d.input j (U,V)
  change ENNReal.ofReal (d.mass j U V * fourPhase p c (D.act R (y.v U)) +
    b * (Z.out f U * d.mass j U V)) ≤ _
  rw [fourPhase.pull D R (e R),←mul_assoc b,mul_comm _ (d.mass j U V),←mul_add,
    ENNReal.ofReal_mul (d.mass_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (a _ c b U) bot_le

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Paths.tilted.step

/-!
# The signed tests propagated up the same tagged history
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

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {t : PrimaryHistory} {σ : HistoryScale}

theorem Schedule.tilted_at (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (x : Density n) (l : ℕ) (hl : l ≤ t.depth) :
    (z.pathsAt h first l hl).tilted (z.bonds.chain first l hl) x (z.flow h first x l hl) := by
  induction l with
  | zero =>
    subst n
    rw [pathsAt,HistoryBonds.chain,flow]
    intro p c b V
    change shiftedReading p c (b * (Chain.stay (t.side 0)).out (fun _ => 1) V) (x.v V) ≤
      shiftedReading p c b (x.v V)
    rw [Chain.out,mul_one]
  | succ i ih =>
    rw [pathsAt,HistoryBonds.chain,flow]
    exact (ih _).step _ _ (z.spin h i hl)

theorem Schedule.tilted_end (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (x : Density n) :
    (z.paths h first side).tilted (z.bonds.through first side) x (z.result h first side x) := by
  subst m
  exact z.tilted_at h first x _ le_rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.tilted_at
#print axioms XuGap.MagneticGrid.Centered.Schedule.tilted_end
