import Cutoff.Pressure
import Cutoff.Sources

/-! # Correction on a prescribed set of fine plaquettes -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (θ : ℝ) (s : Finset (FineFace N))

def gain (U : GaugeField (N*2)) : ℝ :=
  Real.exp (θ * ∑ p ∈ s, WilsonStartup.residual SU.group (n:=N*2) p (fun e => toE (U e)))

lemma gain_empty (U : GaugeField (N*2)) : gain θ ∅ U = 1 := by simp [gain]

lemma gain_full (U : GaugeField (N*2)) :
    gain θ univ U = Real.exp (θ * correction U) := rfl

lemma gain_insert {p : FineFace N} (a : p ∉ s) (U : GaugeField (N*2)) :
    gain θ (insert p s) U = gain θ s U *
      Real.exp (θ * WilsonStartup.residual SU.group (n:=N*2) p (fun e => toE (U e))) := by
  rw [gain,gain,sum_insert a,add_comm,mul_add,Real.exp_add]

lemma gain_ct : Continuous (gain θ s) := by
  apply Continuous.rexp
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨x,⟨⟨i,j⟩,a⟩⟩ _
  simp only [WilsonStartup.residual,surplus_chord,flow_face _ x i j a]
  have e : Continuous fun U : GaugeField (N*2) => size (plaquette U x i j) :=
    ((continuous_subtype_val.comp (plaquette_continuous ..)).sub continuous_const).norm
  exact ((e.pow 6).mul (continuous_const.sub (e.pow 2))).div_const _

variable {θ}
lemma one_le_gain (q : 0 ≤ θ) (U : GaugeField (N*2)) : 1 ≤ gain θ s U := by
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg q (sum_nonneg fun _ _ => le_trans (by positivity) (surplus_bounds _).1)

lemma gain_bound (q : 0 ≤ θ) {t : ℝ} {U : GaugeField (N*2)} (m : U ∈ hard N t) :
    gain θ s U ≤ Real.exp (θ * (s.card * (t^6/16))) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ q
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p _ => (surplus_bounds _).2.trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (SU.group.chord_nonneg _) (m p) 6)
    (by norm_num)

end Paper.FermionFiber
end

/-! ## Partial action changes with the same original Grassmann functional -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (t θ : ℝ)
  (s : Finset (FineFace N)) (O : GaugeField (N*2) → Grassmann N)

/-- Change only the action on the indicated faces. -/
def tilted : ℂ :=
  ∫ U in hard N t, (gain θ s U : ℂ) * ((wilsonWeight β c U:ℂ) * reading O U)
    ∂gaugeMeasure (N*2)

def tiltedMean : ℂ := tilted β c t θ s O / tilted β c t θ s 1

def kept : ℝ :=
  ∫ U in hard N t, gain θ s U * vacuum N β c U ∂gaugeMeasure (N*2)

lemma no_face : tilted β c t θ ∅ O = undivided β c (hard N t) O := by
  simp only [undivided,read_event _ _ (hard_closed N t).measurableSet,tilted,gain_empty,
    Complex.ofReal_one,one_mul]

lemma first_mean : tiltedMean β c t θ ∅ O = restricted β c (hard N t) O := by
  rw [tiltedMean,no_face,no_face,restricted]

variable {c t θ O} (h : IsCutoff c)
include h

lemma tilted_finite (v : Tame O) :
    Integrable (fun U => (gain θ s U : ℂ) * ((wilsonWeight β c U:ℂ) * reading O U))
      (gaugeMeasure (N*2)) :=
  weighted_finite (Complex.continuous_ofReal.comp (gain_ct _ _)) (read_finite h β v)

lemma tilted_one : tilted β c t θ s 1 = (kept β c t θ s : ℂ) * massIntegral N := by
  rw [tilted,kept,← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (gain θ s U:ℂ) * (_ * berezin (_ * 1)) = _
  simp only [test_eval h β,Complex.ofReal_mul,mul_assoc]

lemma kept_bounds (q : 0 ≤ θ) :
    (∫ U in hard N t, vacuum N β c U ∂gaugeMeasure (N*2)) ≤ kept β c t θ s ∧
      kept β c t θ s ≤ Real.exp (θ * (s.card * (t^6/16))) *
        (∫ U in hard N t, vacuum N β c U ∂gaugeMeasure (N*2)) := by
  have i := (vacuum_sum (N:=N) h β).1
  have j := weighted_finite (gain_ct θ s) i
  constructor
  · exact integral_mono i.integrableOn j.integrableOn fun U =>
      le_mul_of_one_le_left (vacuum_nonneg h β U) (one_le_gain s q U)
  rw [← integral_const_mul]
  exact integral_mono_ae j.integrableOn (i.integrableOn.const_mul _)
    ((ae_restrict_mem (hard_closed N t).measurableSet).mono fun U m =>
      mul_le_mul_of_nonneg_right (gain_bound s q m) (vacuum_nonneg h β U))

lemma kept_pos (a : 0 < t) (q : 0 ≤ θ) : 0 < kept β c t θ s :=
  (retained_pos h β (hard_closed N t).measurableSet (hard_free a)).trans_le
    (kept_bounds β s h q).1

lemma tilted_ne (a : 0 < t) (q : 0 ≤ θ) : tilted β c t θ s 1 ≠ 0 := by
  rw [tilted_one β s h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (kept_pos β s h a q).ne') mass_ne

end Paper.FermionFiber
end

/-! ## Signed variation of an ordered source under a single action change -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (t θ : ℝ)
  (O : GaugeField (N*2) → Grassmann N)
  (s : Finset (FineFace N)) (p : FineFace N)

/-- Extra contribution from a single corrected plaquette at the old weight. -/
def rise : ℂ :=
  ∫ U in hard N t, ((gain θ {p} U:ℂ) - 1) *
    ((gain θ s U:ℂ) * ((wilsonWeight β c U:ℂ) * reading O U)) ∂gaugeMeasure (N*2)

def centeredRise : ℂ :=
  rise β c t θ O s p - tiltedMean β c t θ s O * rise β c t θ 1 s p

def actionIncrement : ℂ :=
  centeredRise β c t θ O s p / tilted β c t θ (insert p s) 1

variable {c t θ O p} (h : IsCutoff c)
include h

lemma rise_eq (v : Tame O) (x : p ∉ s) :
    rise β c t θ O s p = tilted β c t θ (insert p s) O - tilted β c t θ s O := by
  rw [rise,tilted,tilted,← integral_sub (tilted_finite β _ h v).integrableOn
    (tilted_finite β _ h v).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [gain_insert θ s x,show ({p}:Finset (FineFace N)) = insert p ∅ by simp, gain_insert θ ∅ (notMem_empty p),gain_empty,one_mul,Complex.ofReal_mul]
  ring

theorem actionIncrement_eq (a : 0 < t) (q : 0 ≤ θ) (v : Tame O) (x : p ∉ s) :
    tiltedMean β c t θ (insert p s) O - tiltedMean β c t θ s O =
      actionIncrement β c t θ O s p := by
  have z := tilted_ne β (insert p s) h a q
  have j : tiltedMean β c t θ s O * tilted β c t θ s 1 = tilted β c t θ s O :=
    div_mul_cancel₀ _ (tilted_ne β s h a q)
  rw [actionIncrement,centeredRise,rise_eq β s h v x,rise_eq (O:=1) β s h (tame_const (1:Grassmann N)) x,
    eq_div_iff z,sub_mul,show tiltedMean β c t θ (insert p s) O *
      tilted β c t θ (insert p s) 1 = tilted β c t θ (insert p s) O from div_mul_cancel₀ _ z]
  linear_combination -j

end Paper.FermionFiber
end

/-! ## The cutoff and action changes for the same normalized lattice correlation -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} {t θ : ℝ}
  (h : IsCutoff c) (a : 0 < t) (q : 0 ≤ θ)
include h a q

theorem all_rises {O : GaugeField (N*2) → Grassmann N} (v : Tame O)
    (n : FineFace N → ℕ) (w : Function.Injective n) (s : Finset (FineFace N)) :
    tiltedMean β c t θ s O - restricted β c (hard N t) O =
      ∑ p ∈ s, actionIncrement β c t θ O (s.filter fun y => n y < n p) p := by
  have z := telescope n w (fun r => -tiltedMean β c t θ r O) s
  rw [first_mean,neg_sub_neg] at z
  refine z.trans (sum_congr rfl fun p _ => ?_)
  rw [neg_sub_neg]
  exact actionIncrement_eq β _ h a q v (fun v => lt_irrefl _ (mem_filter.mp v).2)

theorem combined {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (d : ℝ) (f : (Fin k → Space) → ℂ) (n : FineFace N → ℕ) (w : Function.Injective n) :
    latticeCorrelation (N:=N) d β c Z l f - tiltedMean (N:=N) β c t θ univ (smeared Z l d f) =
      ∑ p, let s := univ.filter fun y => n y < n p
        increment β c t (smeared Z l d f) s p - actionIncrement β c t θ (smeared Z l d f) s p := by
  simp only [sum_sub_distrib]
  rw [← target_change β h a Z l d f n w,
    ← all_rises β h a q (smeared_smooth Z l d f).tame n w univ]
  abel

omit q in
/-- The restricted, action-corrected functional on the right still uses
the original overlap integral. No second fermion law is identified here. -/
theorem tilt_divisor :
    tilted β c t θ (univ : Finset (FineFace N)) 1 =
      (ratio N β c t θ:ℂ) * undivided β c (hard N t) 1 := by
  have u := retained_pos h β (hard_closed N t).measurableSet (hard_free a)
  rw [tilted_one β univ h,undivided,show (1 : GaugeField (N*2) → Grassmann N) =
    fun _ => 1 from rfl,event_eval h β _ (hard_closed N t).measurableSet,← mul_assoc,
    ← Complex.ofReal_mul,ratio,div_mul_cancel₀ _ u.ne']
  rfl

end Paper.FermionFiber
end

/-! ## Exact transfer criterion allowing cancellation between the two changes -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {ι : Type*} {b : Filter ι} {N : ι → ℕ+} {k : ℕ} {c : SU2 → ℝ}
  (β t θ d : ι → ℝ) (Z : ι → Matrix Field Field ℂ)
  (l : Fin k → Field) (f : (Fin k → Space) → ℂ)
  (n : ∀ i, FineFace (N i) → ℕ)
  (h : IsCutoff c) (a : ∀ᶠ i in b, 0 < t i) (q : ∀ᶠ i in b, 0 ≤ θ i)
  (w : ∀ i, Function.Injective (n i))
include h a q w

theorem combined_iff {v : ℂ}
    (u : Tendsto (fun i => tiltedMean (N:=N i) (β i) c (t i) (θ i) univ
      (smeared (Z i) l (d i) f)) b (𝓝 v)) :
    Tendsto (fun i => latticeCorrelation (N:=N i) (d i) (β i) c (Z i) l f) b (𝓝 v) ↔
      Tendsto (fun i => ∑ p, let s := univ.filter fun y => n i y < n i p
        let O := smeared (N:=N i) (Z i) l (d i) f
        increment (β i) c (t i) O s p - actionIncrement (β i) c (t i) (θ i) O s p) b (𝓝 0) := by
  constructor
  · intro m
    have e := m.sub u
    rw [sub_self] at e
    exact e.congr' ((a.and q).mono fun i z => combined _ h z.1 z.2 _ _ _ _ _ (w i))
  intro m
  have e := m.add u
  rw [zero_add] at e
  refine e.congr' ((a.and q).mono fun i z => ?_)
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + _) (combined (β i) h z.1 z.2 (Z i) l (d i) f _ (w i))) |>.symm

end Paper.FermionFiber
end

/-! ## The reflected startup action on the hard event with a plateau -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+}

/-- The two terms of the charge and parity average are written out in
full. There is no transformation of the fermion functional in this identity. -/
theorem symmetrized (A : RG.Clip) (U : GaugeField (N*2)) :
    let V := fun e => toE (U e)
    ((Wilson.energy (G:=SU.group) (n:=N*2) V - ∑ p : FineFace N,
        Design.bulk A * WilsonStartup.residual SU.group (n:=N*2) p V) +
      (Wilson.energy (G:=SU.group) (n:=N*2) (Reef.echo V) - ∑ p : FineFace N,
        Design.bulk A * WilsonStartup.residual SU.group (n:=N*2) p (Reef.echo V))) / 2 =
      Wilson.energy (G:=SU.group) (n:=N*2) V - Design.bulk A * correction U := by
  dsimp only
  rw [echo_energy,← mul_sum,← mul_sum,correction_echo]
  change (_ - _ * correction U + (_ - _ * correction U)) / 2 = _
  ring

theorem changed_weight (A : RG.Clip) (β : ℝ) {c : SU2 → ℝ} {r t : ℝ}
    (a : ∀ g, size g ≤ r → c g = 1) (b : t ≤ r)
    {U : GaugeField (N*2)} (m : U ∈ hard N t) :
    gain (β * Design.bulk A) univ U * wilsonWeight β c U =
      Real.exp (β * ((N*2:ℕ+).val^4 * 6:ℕ)) *
        Real.exp (-(β * (Wilson.energy (G:=SU.group) (n:=N*2) (fun e => toE (U e)) -
          Design.bulk A * correction U))) := by
  rw [gain_full,hard_action β a b m,mul_left_comm,← Real.exp_add,Wilson.energy]
  congr 2
  ring

end Paper.FermionFiber
end

/-! ## Comparison in the given startup normalization -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+}

def startup (A : RG.Clip) (β t : ℝ) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U in hard N t, (Real.exp (-(β * (Wilson.energy (G:=SU.group) (n:=N*2)
    (fun e => toE (U e)) - Design.bulk A * correction U))):ℂ) * reading O U ∂gaugeMeasure (N*2)

variable (A : RG.Clip) (β : ℝ) {c : SU2 → ℝ} {r t : ℝ}
  (a : ∀ g, size g ≤ r → c g = 1) (b : t ≤ r)
include a b

theorem tilted_startup (O : GaugeField (N*2) → Grassmann N) :
    tilted β c t (β * Design.bulk A) univ O =
      (Real.exp (β * ((N*2:ℕ+).val^4 * 6:ℕ)):ℂ) * startup A β t O := by
  rw [tilted,startup,← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem (hard_closed N t).measurableSet).mono fun U m => ?_)
  dsimp only
  rw [← mul_assoc,← Complex.ofReal_mul,changed_weight A β a b m,Complex.ofReal_mul,mul_assoc]

theorem startup_ratio (O : GaugeField (N*2) → Grassmann N) :
    tiltedMean β c t (β * Design.bulk A) univ O =
      startup A β t O / startup (N:=N) A β t 1 := by
  rw [tiltedMean,tilted_startup A β a b,tilted_startup A β a b,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

theorem startup_ne (h : IsCutoff c) (p : 0 < t) (l : 0 ≤ β) (k : A.direct ≤ 1) :
    startup (N:=N) A β t 1 ≠ 0 := by
  have z := tilted_ne β (univ : Finset (FineFace N)) h p
    (mul_nonneg l (show 0 ≤ Design.bulk A from sub_nonneg.mpr k))
  rw [tilted_startup A β a b] at z
  exact right_ne_zero_of_mul z

end Paper.FermionFiber
end
