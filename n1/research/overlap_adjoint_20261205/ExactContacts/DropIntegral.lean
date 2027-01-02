import ExactContacts.DropEnvelope

/-!
# The averaged change is quadratic in the radius on the complete schedule
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {a b d : ℝ} {f : ℝ → ℝ}

def rises (a b c : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → c*(y-x) ≤ f y - f x

theorem rises.mono (s : rises a b c f) (k : 0 < c) : MonotoneOn f (Set.Icc a b) := by
  intro x u y v h
  exact sub_nonneg.mp ((mul_nonneg k.le (sub_nonneg.mpr h)).trans (s x u y v h))

theorem change_on (k : 0 < c) (s : rises a b c f) (m : h ≤ f a) (w : x ∈ Set.Icc a b) :
    0 ≤ f x - h := sub_nonneg.mpr (m.trans (s.mono k ⟨le_rfl,w.1.trans w.2⟩ w w.1))

theorem change_int (u : a ≤ b) (p : 0 ≤ h) (k : 0 < c) (s : rises a b c f) (m : h ≤ f a) :
    IntegrableOn (fun x => l.change (f x) h) (Set.Icc a b) := by
  have j : AntitoneOn (fun x => l.average (f x-h)) (Set.Icc a b) :=
    fun _ q _ t e => l.antitone (change_on k s m q) (change_on k s m t)
      (sub_le_sub_right (s.mono k q t e) _)
  have v (x) (w : x ∈ Set.Icc a b) : 0 ≤ f x+h := by linarith [change_on k s m w]
  have z : AntitoneOn (fun x => l.average (f x+h)) (Set.Icc a b) :=
    fun _ q _ t e => l.antitone (v _ q) (v _ t) (add_le_add_right (s.mono k q t e) _)
  rw [←intervalIntegrable_iff_integrableOn_Icc_of_le u]
  rw [←Set.uIcc_of_le u] at j z
  exact (j.intervalIntegrable.sub z.intervalIntegrable).const_mul _

theorem averaged_change (u : a ≤ b) (p : 0 ≤ h) (k : 0 < c) (s : rises a b c f) (m : h ≤ f a) :
    (∫ x in Set.Icc a b, l.change (f x) h) ≤
      2*h^2/c * l.average (f a-h) := by
  let d := 2*h/c
  have d₀ : 0 ≤ d := by unfold d;positivity
  have v : 2*h ≤ c*d := by unfold d;rw [mul_div_cancel₀ _ k.ne']
  have e := l.upper_antitone u (s.mono k) m
  have t : Antitone (fun x => l.upper f a b h (x+d)) :=
    fun _ _ q => e (add_le_add_right q _)
  have i : IntervalIntegrable (l.gain f a b h d) volume a b :=
    (e.intervalIntegrable.sub t.intervalIntegrable).const_mul h
  refine (setIntegral_mono_on (l.change_int u p k s m)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le u).mp i) measurableSet_Icc
      (fun _ w => l.gain_major p k v s m w)).trans ?_
  rw [←setIntegral_congr_set Ioc_ae_eq_Icc,←intervalIntegral.integral_of_le u]
  unfold gain
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (drop_bound (a:=a) (b:=b) d₀ e
    (fun x => l.upper_nn x)) p).trans_eq ?_
  rw [upper,if_pos u,max_self]
  unfold d
  ring

end TiltLaw

end ExactContacts.Curvature
