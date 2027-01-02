import WindowPrice
import WindowProbe

/-! # One positive total-bilinear measurement for each separation window

Only a comparison observable uses the row (D,D). No change to the
field mixing in the correlations being bounded is needed.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
namespace Paper.Occupied
open MeasureTheory Reflection ConnectedCutoff
open scoped SchwartzMap ComplexOrder
noncomputable section
variable {N : ℕ+} {j : ℕ}

def totalBilinear (D : ℝ) : Matrix Field Field ℂ := fun _ f =>
  match f with
  | .bilinear _ => D
  | .strength _ _ _ => 0

variable (a β : ℝ) (c : SU2 → ℝ) (D : ℝ)
    {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (he : ∀ O : GaugeField (N*2) → Grassmann N, expectation β c O =
      baseMoment (opposite N) μ O / (massPartition (opposite N) μ 0 : ℂ))
include h he

theorem totalBilinear_site (x : Fin j → Lattice N) (hd : Function.Injective x) :
    expectation β c (column x (fun _ => .bilinear false) (totalBilinear D)) =
      ↑((2*D)^j * ∑ b : Fin j → Bool,
        ‖sigmaSiteMoment (opposite N) μ (fun i => (x i,b i))‖ : ℝ) := by
  rw [he,mixed_signed_reading _ h x hd (fun _ => false) _ (fun _ _ _ _ => rfl),
    Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [totalBilinear,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    ← Complex.eq_coe_norm_of_nonneg (sigmaSiteMoment_nonneg _ h _)]
  rw [mul_pow]
  ring

theorem totalBilinear_reading (f : 𝓢(Fin j → Space,ℂ)) (hf : TimeOrdered f) :
    (latticeCorrelation (N:=N) a β c (totalBilinear D) (fun _ => .bilinear false) f).re =
      ∑ x : Fin j → Lattice N, |a|^(4*j) * (2*D)^j * (f (fun i => position a (x i))).re *
        ∑ b : Fin j → Bool, ‖sigmaSiteMoment (opposite N) μ (fun i => (x i,b i))‖ := by
  rw [latticeCorrelation,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hz : f (fun i => position a (x i)) = 0
  · simp [hz]
  change ((a:ℂ)^(4*j) * _ * expectation β c
    (column x (fun _ => .bilinear false) (totalBilinear D))).re = _
  rw [totalBilinear_site β c D h he x (ordered_sites_injective a x f hf hz),
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    (show Even (4*j) from ⟨2*j,by omega⟩).pow_abs]
  ring

theorem totalBilinear_window (hD : 0 ≤ D) (r : ℕ) (f : 𝓢(Fin j → Space,ℂ))
    (hf : TimeOrdered f) (hp : ∀ y, 0 ≤ (f y).re)
    (hu : ∀ y, orderedWindow r y → 1 ≤ (f y).re) :
    |a|^(4*j) * (2*D)^j * chiralVariation μ a j r ≤
      (latticeCorrelation (N:=N) a β c (totalBilinear D) (fun _ => .bilinear false) f).re := by
  rw [totalBilinear_reading a β c D h he f hf,chiralVariation,Finset.mul_sum]
  have hs (x : Fin j → Lattice N) : 0 ≤
      ∑ b : Fin j → Bool, ‖sigmaSiteMoment (opposite N) μ (fun i => (x i,b i))‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (chiralWindow N a j r)) (fun x _ _ =>
      mul_nonneg (mul_nonneg (by positivity) (hp _)) (hs x)))
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hs x)
  exact le_mul_of_one_le_right (by positivity) (hu _ ((chiralWindow_mem a r x).mp hx))

end
end Paper.Occupied
