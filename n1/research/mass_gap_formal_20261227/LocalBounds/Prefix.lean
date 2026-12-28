import LocalBounds.Series
import LocalBounds.SpectralMesh

/-!
# Exact identification of every output prefix with a double cut

This telescoping argument preserves equality at spectral atoms. It
also identifies the finite prefix used for local smears with the
Fourier convolution used for the transfer cone. Only the input factor
is kept at the original energy when the output prefix increases.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

local notation "Test" => SchwartzMap Momentum ℂ

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν} (B : Boosts S)
    {E a b : ℝ} {D : ℝ → Op H} {K : ℝ} {p : ℕ}

def Compose.prefixOrbit (D : ℝ → Op H) (E b : ℝ) (x : Momentum) : Op H :=
  (B.tr b).L (param E x) * ((↑((E^5)⁻¹) : ℂ) • D b) * rhsBand B E x

theorem Compose.spectral_nest (S : Model H ν) (hab : a ≤ b) :
    S.P b * S.P a = S.P a := by
  have h (e : ℝ) : MeasurableSet (Spectral.low e) := measurableSet_le measurable_fst measurable_const
  ext v
  change S.proj (Spectral.low b) (S.proj (Spectral.low a) v) = S.proj (Spectral.low a) v
  have q : Spectral.low a ⊆ Spectral.low b := fun _ hp => le_trans hp hab
  rw [S.inter (h b) (h a),inter_eq_self_of_subset_right q]

theorem Compose.right_nest (hea : E ≤ a) (x : Momentum) :
    S.P a * rhsBand B E x = rhsBand B E x := by
  let y := -Spectral.split (param E x)
  have h : rhsBand B E x = S.P E * S.L E y :=
    (S.L_cut le_rfl y).1.trans (S.L_cut le_rfl y).2.symm
  rw [h,← mul_assoc,spectral_nest S hea]

theorem Compose.right_full (heb : E ≤ b) (x : Momentum) :
    (B.tr b).R (param E x) * S.P E = rhsBand B E x :=
  (S.L_cut heb _).1.trans (S.L_cut le_rfl _).1.symm

variable (nest : ∀ a b, 0 < a → a ≤ b → D a = S.P a * D b * S.P a)

include nest in
theorem Compose.prefix_nested (hE : 0 < E) (hea : E ≤ a) (hab : a ≤ b) (x : Momentum) :
    S.P a * prefixOrbit B D E b x = prefixOrbit B D E a x := by
  have l : S.P a * (B.tr b).L (param E x) = (B.tr a).L (param E x) * S.P a :=
    (S.L_cut hab _).2.trans (S.L_cut le_rfl _).1.symm
  rw [prefixOrbit,prefixOrbit,← mul_assoc,← mul_assoc,l,nest a b (hE.trans_le hea) hab]
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc,right_nest B hea]

private theorem band_eq (D : ℝ → Op H) (E : ℝ) (j : ℕ) (x : Momentum) :
    orbitBand B D E j x = pieceQ S E j * prefixOrbit B D E (roof E j) x := by
  simp only [orbitBand,lhsBand,prefixOrbit,roof,D6.scaled,mul_assoc]

include nest in
theorem Compose.sum_prefix (hE : 0 < E) (j : ℕ) (x : Momentum) :
    ∑ i ∈ Finset.range (j+1), orbitBand B D E i x = prefixOrbit B D E (roof E j) x := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one,band_eq,slice_zero]
    simpa only [roof,Nat.cast_zero,add_zero,one_mul] using
      prefix_nested B nest hE le_rfl le_rfl x
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,band_eq,slice_next S hE,sub_mul,
      prefix_nested B nest hE (roof_low hE (j+1)) le_rfl,
      prefix_nested B nest hE (roof_low hE j) (roof_next hE j)]
    abel

variable [CompleteSpace H]

def Compose.prefixOp (D : ℝ → Op H) (E b : ℝ) (f : Test) : Op H :=
  ∫ x, f x • prefixOrbit B D E b x

omit [CompleteSpace H] in
theorem Compose.prefix_integrable (D : ℝ → Op H) (E b : ℝ) (f : Test) :
    Integrable (fun x => f x • prefixOrbit B D E b x) := by
  have cont : Continuous (fun x => (B.tr b).L (param E x)) :=
    (B.tr b).diffL.continuous.comp
      (coordinates.continuous.comp (continuous_const.smul continuous_id))
  refine smear_integrable volume f ((cont.mul continuous_const).mul (rhs_cont B E))
    (M := ‖(↑((E^5)⁻¹) : ℂ) • D b‖) ?_
  intro x
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (rhs_contract B E x)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((B.tr b).normL _))

include nest in
theorem Compose.integrated_prefix (hE : 0 < E) (j : ℕ) (f : Test) :
    ∑ i ∈ Finset.range (j+1), integrated B D E i f = prefixOp B D E (roof E j) f := by
  change ∑ i ∈ Finset.range (j+1), (∫ x, f x • orbitBand B D E i x) = _
  rw [← integral_finset_sum _ (fun i _ => band_integrable B D E i f),prefixOp]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.smul_sum,sum_prefix B nest hE]

variable (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)

include nest in
theorem Compose.prefix_limit (hE : 0 < E) (f : Test) :
    Tendsto (fun j => prefixOp B D E (roof E j) f) atTop (𝓝 (fullColumn B hk poly E f)) := by
  have h := (series_limit B hk poly hE f).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,integrated_prefix B nest hE] using h

include nest in
theorem Compose.input_projection (hE : 0 < E) (f : Test) :
    S.P E * fullColumn B hk poly E f = prefixOp B D E E f := by
  let M : Op H →L[ℂ] Op H := ContinuousLinearMap.mul ℂ _ (S.P E)
  have h := (M.continuous.tendsto _).comp (prefix_limit B nest hk poly hE f)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards with j
  change prefixOp B D E E f = M (prefixOp B D E (roof E j) f)
  rw [prefixOp,prefixOp,← M.integral_comp_comm (prefix_integrable B D E (roof E j) f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  exact congrArg (fun A : Op H => f x • A) (prefix_nested B nest hE le_rfl (roof_low hE j) x).symm

omit [CompleteSpace H] in
theorem Compose.prefix_convolution (D : ℝ → Op H) (E b : ℝ) (f : Test) :
    prefixOp B D E b f = convolution (B.tr b).L (B.tr E).L
      (((↑((E^5)⁻¹) : ℂ) • D b) * S.P E) E⁻¹ f := by
  apply integral_congr_ae
  filter_upwards with x
  have r : rhsBand B E x = S.P E * (B.tr E).L (-param E x) := by
    change S.L E (-Spectral.split (param E x)) * S.P E =
      S.P E * S.L E (Spectral.split (-param E x))
    rw [map_neg]
    exact (S.L_cut le_rfl _).1.trans (S.L_cut le_rfl _).2.symm
  simp only [prefixOrbit,r,param,mul_assoc]

include nest in
theorem Compose.unbounded_support : MomentumColumn axis (fullColumn B hk poly) := by
  apply whole_column (tr := B.tr) (fun _ he => forward_mesh B he)
  filter_upwards [self_mem_nhdsWithin] with E (hE : 0 < E)
  intro f x
  refine ⟨roof E,fun j => ((↑((E^5)⁻¹) : ℂ) • D (roof E j)) * S.P E,
    fun j => hE.trans_le (roof_low hE j),?_⟩
  have h := ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp
    (prefix_limit B nest hk poly hE f)
  simpa only [Function.comp_def,prefix_convolution,ContinuousLinearMap.apply_apply] using h

include nest in
theorem Compose.double_window : PhysicalWindow S.P D (fullColumn B hk poly) := by
  apply window (tr := B.tr) (fun _ he => forward_mesh B he)
  filter_upwards [self_mem_nhdsWithin] with E (hE : 0 < E)
  intro f x
  have band : D E * S.P E = D E := by
    calc
      _ = (S.P E * D E * S.P E) * S.P E := by rw [← nest E E hE le_rfl]
      _ = S.P E * D E * S.P E := by rw [mul_assoc _ (S.P E),spectral_nest S le_rfl]
      _ = _ := (nest E E hE le_rfl).symm
  have h := (input_projection B nest hk poly hE f).trans (prefix_convolution B D E E f)
  rw [smul_mul_assoc,band] at h
  have normed : S.P E * fullColumn B hk poly E f =
      (↑((E^5)⁻¹) : ℂ) • convolution (B.tr E).L (B.tr E).L (D E) E⁻¹ f := by
    rw [h,convolution,convolution,← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_smul_comm,smul_mul_assoc,smul_comm]
  rw [← ContinuousLinearMap.mul_apply,normed,ContinuousLinearMap.smul_apply,smul_smul,
    ← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity : E^5 ≠ 0),Complex.ofReal_one,one_smul]

#print axioms XuGap.Compose.spectral_nest
#print axioms XuGap.Compose.right_nest
#print axioms XuGap.Compose.right_full
#print axioms XuGap.Compose.prefix_nested
#print axioms XuGap.Compose.sum_prefix
#print axioms XuGap.Compose.prefix_integrable
#print axioms XuGap.Compose.integrated_prefix
#print axioms XuGap.Compose.prefix_limit
#print axioms XuGap.Compose.input_projection
#print axioms XuGap.Compose.prefix_convolution
#print axioms XuGap.Compose.unbounded_support
#print axioms XuGap.Compose.double_window
end XuGap
