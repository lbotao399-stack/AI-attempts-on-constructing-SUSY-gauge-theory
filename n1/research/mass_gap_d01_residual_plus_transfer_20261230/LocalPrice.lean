import MassLift.Assemble
import MassLift.Change

/-! A common local price at the reference cell for two actual scalar prescriptions. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {z : Scalar}

def testLinear (z : Scalar) : Prop :=
  ∀ i N V, IsLinearMap ℂ (z i N V)

def rate (h : testLinear z) (i N : ℕ) : Rates :=
  fun V => (h i N V).mk' _

theorem rate_eval (h : testLinear z) (i N : ℕ) (V : Label) (f : Test) :
    rate h i N V f = z i N V f := rfl

/-- Both functionals use the same action and field map. Neither scalar
needs to be bounded on its own. -/
theorem local_price {A : Finset Label} (hA : ∀ V ∈ A, V ∈ D.G)
    (b : ScalarCentred D) (b' : ScalarCentred (reset D z)) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      vac (massless tr) i N ≠ 0 →
      ∀ V ∈ A, ∀ f : Test, tsupport f ⊆ Metric.closedBall 0 (2*D.a₀) →
        UnitTest r f → ‖z i N V f - D.z i N V f‖ ≤ K := by
  obtain ⟨B,hB,p,hp⟩ := bounded b A (2*D.a₀) hA
  obtain ⟨C,hC,q,hq⟩ := bounded b' A (2*D.a₀) hA
  refine ⟨B+C,max p q,add_nonneg hB hC,?_⟩
  filter_upwards [hp,hq] with i hi hi'
  filter_upwards [hi,hi'] with N hn hn' hv V hV f hs hf
  have hb := hn V hV f hs fun j hj => hf j (hj.trans (le_max_left p q))
  have hc := hn' V hV f hs fun j hj => hf j (hj.trans (le_max_right p q))
  have e : z i N V f - D.z i N V f = marginal D i N V f - marginal (reset D z) i N V f := by
    unfold marginal
    change _ = wordVal D.R D.z i N [(V,f)] - wordVal D.R z i N [(V,f)]
    rw [wordVal_single _ _ hv,wordVal_single _ _ hv]
    ring
  exact e ▸ (norm_sub_le _ _).trans (add_le_add hb hc)

theorem linear_rescale {r : ℕ} {E : Test →ₗ[ℂ] ℂ} {K a : ℝ}
    (h : ∀ f : Test, tsupport f ⊆ Metric.closedBall 0 (2*a) → UnitTest r f → ‖E f‖ ≤ K)
    (ha : 0 < a) (v : E4) {f : Test} (hf : UnitTest r f) :
    ‖E (shiftT (-v) (cut ha v f))‖ ≤ cutBound ha r * K := by
  let t := cutBound ha r
  have ht := cut_pos ha r
  let g := shiftT (-v) (cut ha v f)
  have hs : tsupport ((t : ℂ)⁻¹ • g : Test) ⊆ Metric.closedBall 0 (2*a) :=
    by
      refine Set.Subset.trans ?_ (cut_return ha v f)
      exact closure_mono fun x hx e => hx (by simp [g,e])
  have hu : UnitTest r ((t : ℂ)⁻¹ • g) := by
    intro n hn
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real,Real.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht,mul_one]
    exact cut_norm ha v hf hn
  have hp := h _ hs hu
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht] at hp
  exact hp

#print axioms MassLift.testLinear
#print axioms MassLift.rate
#print axioms MassLift.rate_eval
#print axioms MassLift.local_price
#print axioms MassLift.linear_rescale

end MassLift
end
