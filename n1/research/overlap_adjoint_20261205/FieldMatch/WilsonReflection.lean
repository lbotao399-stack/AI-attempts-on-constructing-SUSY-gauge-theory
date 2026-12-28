import WilsonReading
import ShortControl
import WindowPrice

/-!
# Reflected control for a local subtraction of either parity on all bands
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ} {z : UniformGradient.Z}
    {hz : det z (perp z) = 1} {ℓ : Fin 4 → Λ} {w : Momentum}
variable {A q} (D : GradedLabels A P q encode)

variable {n : ℕ} {p : Bool} {X : ℝ → ℝ → H →L[ℂ] H}

def wilsonLabels (C : MultipletChart Z F) (O : Fin n → V) := fun i => C.full (O i)

omit [MeasurableSpace L] in
theorem wilson_parity (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i))
    (c : Fin n → ℂ) : SingleParity F p (∑ i, c i • O i) := by
  intro u
  simp only [map_sum,map_smul]
  exact Finset.sum_eq_zero fun i _ => by rw [ho i u,smul_zero]

include D in
theorem wilson_space (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i)) (c : Fin n → ℝ → ℂ) :
    ∃ U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H), FiniteDimensional ℂ U ∧
      shortSpace (resolved P) q U ∧
      ∀ t, shortRestrict (wilsonTerms c (wilsonLabels C O) t) ∈ U := by
  obtain ⟨L,hL⟩ := short_restrict_linear (H := H)
  let T := L.comp C.full
  let U := Submodule.span ℂ (Set.range (fun i => T (O i)))
  refine ⟨U,FiniteDimensional.span_of_finite ℂ (Set.finite_range _),?_,?_⟩
  · intro b
    obtain ⟨d,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ
      (v := fun i => T (O i))).mp b.property
    refine ⟨p,_,heat_from_label D same split (wilson_parity O ho d) le_rfl,?_⟩
    rw [← hL]
    change T (∑ i, d i • O i) = b.val
    simp only [map_sum,map_smul]
    exact e
  intro t
  have e : wilsonTerms c (wilsonLabels C O) t = C.full (∑ i, c i t • O i) := by
    funext d
    simp only [wilsonTerms,wilsonLabels,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  rw [e,← hL]
  change T (∑ i, c i t • O i) ∈ U
  simp only [map_sum,map_smul]
  exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

include D in
theorem wilson_window_control (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hx : wilsonGrowth X)
    (field : ∀ t, 0 ≤ t → heatField (resolved P) q p ((1/2) * Real.exp (-t)) (X t))
    (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i)) (c : Fin n → ℝ → ℂ)
    {a r B : ℝ} (ha : 0 < a) (hr : 0 < r) (hB : 0 ≤ B)
    (ht : windowVacuum (s.Ω:H) (X - wilsonTerms c (wilsonLabels C O)) a r B) :
    heatCompatible J X ∧
    (∀ i, heatCompatible J (fun _ => wilsonLabels C O i)) ∧
    (∀ i, ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d →
      weightedCut J (b+1) d (wilsonLift J b (C.full (O i))) = C.full (O i) d) ∧
    heatCompatible J (X - wilsonTerms c (wilsonLabels C O)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℕ, heatControl J (X - wilsonTerms c (wilsonLabels C O)) δ m := by
  obtain ⟨cut,hg,time⟩ := heat_shared P q same
  have bands := fun d (hd : 0 < d) => cut d hd.le
  have net := heat_measured_net D same split loc cyclic
  have comp (i) : heatCompatible J (fun _ => C.full (O i)) := by
    apply heat_field_compatible (P := resolved P) (q := q) (p := p) (c := 0) bands
    intro t _
    rw [zero_mul]
    exact heat_from_label D same split (ho i) le_rfl
  let Y := wilsonTerms c (wilsonLabels C O)
  have diff (t : ℝ) (ht : 0 ≤ t) :
      heatField (resolved P) q p ((1/2) * Real.exp (-t)) ((X-Y) t) := by
    have e : Y t = C.full (∑ i, c i t • O i) := by
      funext d
      simp only [Y,wilsonTerms,wilsonLabels,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    rw [Pi.sub_apply,e]
    exact heat_subtract (field t ht)
      (heat_from_label D same split (wilson_parity O ho fun i => c i t) (by positivity))
  have hc := heat_field_compatible bands diff
  have base : shortPrice X := by
    obtain ⟨C,N,m,hC,hN,k⟩ := hx
    exact ⟨C,N,m,hN,hC,(eventually_ge_atTop 0).mono k⟩
  obtain ⟨U,fd,hs,mem⟩ := wilson_space D same split O ho c
  obtain ⟨A,N,k,_,price⟩ := window_price loc hg bands time net hs mem base hc ha hr ht
  have small := heat_short_physical loc hg bands time diff
  obtain ⟨j,ctrl⟩ := window_control hc net small (by norm_num) ha hB ht
    (half_lt_self hr) (half_pos hr) price
  refine ⟨heat_field_compatible bands field,comp,?_,hc,r/2,half_pos hr,j,ctrl⟩
  exact fun i => wilson_lift _ (comp i) (short_bound (heat_from_label D same split (ho i) le_rfl))

include D in
theorem wilson_reflected_control (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hx : wilsonGrowth X)
    (field : ∀ t, 0 ≤ t → heatField (resolved P) q p ((1/2) * Real.exp (-t)) (X t))
    (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i)) (c : Fin n → ℝ → ℂ)
    (test : shortTest J s.Ω X (wilsonTerms c (wilsonLabels C O))) :
    heatCompatible J X ∧
    (∀ i, heatCompatible J (fun _ => wilsonLabels C O i)) ∧
    (∀ i, ∀ᶠ b : ℕ in atTop, ∀ d, 0 < d →
      weightedCut J (b+1) d (wilsonLift J b (C.full (O i))) = C.full (O i) d) ∧
    heatCompatible J (X - wilsonTerms c (wilsonLabels C O)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℕ, heatControl J (X - wilsonTerms c (wilsonLabels C O)) δ m := by
  obtain ⟨cut,hg,_⟩ := heat_shared P q same
  have bands := fun d (hd : 0 < d) => cut d hd.le
  have comp (i) : heatCompatible J (fun _ => C.full (O i)) := by
    apply heat_field_compatible (P := resolved P) (q := q) (p := p) (c := 0) bands
    intro t _
    rw [zero_mul]
    exact heat_from_label D same split (ho i) le_rfl
  have hc := wilson_diff_compatible (O := wilsonLabels C O)
    (heat_field_compatible bands field) comp c
  obtain ⟨B,r,hB,hr,ht⟩ := short_test_bound hg hc test
  exact wilson_window_control D same split loc cyclic hx field O ho c
    (by norm_num : (0:ℝ) < 1/2) hr (mul_nonneg (Real.exp_pos 1).le hB) (window_of_heat hg hc ht)

include D in
theorem wilson_window_iff (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hx : wilsonGrowth X)
    (field : ∀ t, 0 ≤ t → heatField (resolved P) q p ((1/2) * Real.exp (-t)) (X t))
    (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i)) :
    windowDistance (s.Ω:H) X (wilsonLabels C O) ↔
      ∃ (c : Fin n → ℝ → ℂ) (δ : ℝ) (m : ℕ), 0 < δ ∧
        heatControl J (X - wilsonTerms c (wilsonLabels C O)) δ m := by
  rw [window_fit]
  constructor
  · rintro ⟨c,a,r,B,ha,hr,hB,ht⟩
    obtain ⟨_,_,_,_,δ,hd,m,ctrl⟩ :=
      wilson_window_control D same split loc cyclic hx field O ho c ha hr hB ht
    exact ⟨c,δ,m,hd,ctrl⟩
  rintro ⟨c,δ,m,hd,ctrl⟩
  exact ⟨c,window_of_control hd ctrl (s.Ω:H)⟩

include D in
theorem wilson_reflection (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hx : wilsonGrowth X) (hm : wilsonMeasurable X)
    (field : ∀ t, 0 ≤ t → heatField (resolved P) q p ((1/2) * Real.exp (-t)) (X t))
    (O : Fin n → V) (ho : ∀ i, SingleParity F p (O i)) (c : Fin n → ℝ → ℂ)
    (h : ∀ i t, 0 ≤ t → IntervalIntegrable (c i) volume 0 t)
    (test : shortTest J s.Ω X (wilsonTerms c (wilsonLabels C O))) :
    ∀ᶠ b : ℕ in atTop, ∃ W : WilsonWord (H →L[ℂ] H),
      (∀ t, W.field t = heatOperator J X b t) ∧
      (∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut J (b+1) d (W.field t) = X t d) ∧
      (∀ d, 0 < d → ∀ t, weightedCut J (b+1) d (∑ i, W.c i t • W.O i) =
        wilsonTerms c (wilsonLabels C O) t d) ∧
      (∀ fp, W.localPart fp = ∑ i, fp.value (c i) • wilsonLift J b (C.full (O i))) := by
  obtain ⟨orig,_,coeff,hc,δ,hd,m,ctrl⟩ :=
    wilson_reflected_control D same split loc cyclic hx field O ho c test
  exact wilson_assemble c (wilsonLabels C O) h orig hx hm coeff hc hd ctrl

#print axioms XuGap.EnergyUnits.wilson_window_control
#print axioms XuGap.EnergyUnits.wilson_window_iff
#print axioms XuGap.EnergyUnits.wilson_reflected_control
#print axioms XuGap.EnergyUnits.wilson_parity
#print axioms XuGap.EnergyUnits.wilson_space
#print axioms XuGap.EnergyUnits.wilson_reflection

end EnergyUnits
end XuGap
