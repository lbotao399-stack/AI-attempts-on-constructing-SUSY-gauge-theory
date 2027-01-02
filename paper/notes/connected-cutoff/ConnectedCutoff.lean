import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A discrete connected insertion for nested hard constraints.
The marked and empty densities are evaluated after Berezin integration.
No pointwise inverse of the vacuum density or of a cutoff occurs. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Paper.ConnectedCutoff
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F V : X → ℂ}

/-- Center on the smaller set, normalize by the larger set. -/
theorem remove_one (hF : Integrable F μ) (hV : Integrable V μ)
    {s t : Set X} (ht : MeasurableSet t) (h : t ⊆ s)
    (hs0 : (∫ x in s, V x ∂μ) ≠ 0) (ht0 : (∫ x in t, V x ∂μ) ≠ 0) :
    (∫ x in s, F x ∂μ) / (∫ x in s, V x ∂μ) -
    (∫ x in t, F x ∂μ) / (∫ x in t, V x ∂μ) =
    (∫ x in s \ t, F x - ((∫ y in t, F y ∂μ) / (∫ y in t, V y ∂μ)) * V x ∂μ) /
      (∫ x in s, V x ∂μ) := by
  rw [integral_sub hF.integrableOn (hV.integrableOn.const_mul _), integral_const_mul,
      setIntegral_sdiff ht hF.integrableOn h, setIntegral_sdiff ht hV.integrableOn h]
  field_simp
  ring

/-- The masks may be in any order. Several plaquettes may be changed at once. -/
theorem telescope (hF : Integrable F μ) (hV : Integrable V μ)
    (s : ℕ → Set X) (hm : ∀ i, MeasurableSet (s i)) (hd : ∀ i, s (i+1) ⊆ s i)
    (hv : ∀ i, (∫ x in s i, V x ∂μ) ≠ 0) (n : ℕ) :
    (∫ x in s 0, F x ∂μ) / (∫ x in s 0, V x ∂μ) -
    (∫ x in s n, F x ∂μ) / (∫ x in s n, V x ∂μ) =
    ∑ i ∈ Finset.range n,
      (∫ x in s i \ s (i+1), F x -
        ((∫ y in s (i+1), F y ∂μ) / (∫ y in s (i+1), V y ∂μ)) * V x ∂μ) /
        (∫ x in s i, V x ∂μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← remove_one hF hV (hm (n+1)) (hd n) (hv n) (hv (n+1))]
    abel

/-- Each price is for a centered numerator relative to the *previous* vacuum.
None of the individual uncentered errors has to be summable. -/
theorem bound (hF : Integrable F μ) (hV : Integrable V μ)
    (s : ℕ → Set X) (hm : ∀ i, MeasurableSet (s i)) (hd : ∀ i, s (i+1) ⊆ s i)
    (hv : ∀ i, (∫ x in s i, V x ∂μ) ≠ 0) (n : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i < n, ‖∫ x in s i \ s (i+1), F x -
        ((∫ y in s (i+1), F y ∂μ) / (∫ y in s (i+1), V y ∂μ)) * V x ∂μ‖ ≤
        b i * ‖∫ x in s i, V x ∂μ‖) :
    ‖(∫ x in s 0, F x ∂μ) / (∫ x in s 0, V x ∂μ) -
       (∫ x in s n, F x ∂μ) / (∫ x in s n, V x ∂μ)‖ ≤ ∑ i ∈ Finset.range n, b i := by
  rw [telescope hF hV s hm hd hv n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hv i))).mpr (hb i (Finset.mem_range.mp hi))

end Paper.ConnectedCutoff

namespace Paper.ConnectedCutoff
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G V W : X → ℂ}

/-- Allow both the weight and the inserted polynomial to change. The first
term therefore retains any change of coupling or of the fitted columns. -/
theorem retuned (hF : Integrable F μ) (hG : Integrable G μ)
    (hV : Integrable V μ) (hW : Integrable W μ)
    (hv : (∫ x, V x ∂μ) ≠ 0) (hw : (∫ x, W x ∂μ) ≠ 0) :
    (∫ x, F x ∂μ) / (∫ x, V x ∂μ) - (∫ x, G x ∂μ) / (∫ x, W x ∂μ) =
    (∫ x, (F x - G x) - ((∫ y, G y ∂μ) / (∫ y, W y ∂μ)) * (V x - W x) ∂μ) /
      (∫ x, V x ∂μ) := by
  have h1 : Integrable (fun x => F x - G x) μ := hF.sub hG
  have h2 : Integrable (fun x => V x - W x) μ := hV.sub hW
  rw [integral_sub h1 (h2.const_mul _),
    integral_const_mul,integral_sub hF hG,integral_sub hV hW]
  field_simp
  ring

end Paper.ConnectedCutoff
