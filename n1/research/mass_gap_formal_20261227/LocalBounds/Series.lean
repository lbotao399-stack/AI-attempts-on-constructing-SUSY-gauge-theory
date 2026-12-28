import LocalBounds.Flows

/-!
# Construction of the two full lift columns by an operator norm series

Only the unscaled polynomial bound is used to define the series.
For each fixed E > 0 and test the norm majorant is summable. Uniform
small-energy bounds will be applied separately by D6 after the strict
vacuum input is available.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

local notation "Test" => SchwartzMap Momentum ℂ
local notation "lo" => 𝓝[>] (0 : ℝ)
local notation "vol" => (volume : Measure Momentum)

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {ν : Measure X} {S : Model H ν} (B : Boosts S)
    {E : ℝ} {Ω : H} {D : ℝ → Op H} {K : ℝ} {p : ℕ}

theorem Compose.band_integrable (D : ℝ → Op H) (E : ℝ) (j : ℕ) (f : Test) :
    Integrable (fun x => f x • orbitBand B D E j x) :=
  smear_integrable vol f (orbit_cont B D E j) (orbit_norm B D E j)

private theorem weight_series : Summable (fun j : ℕ => 1 / (1+(j:ℝ))^2) := by
  refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) ?_
  intro n
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => band_telescope i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i : ℕ => 1 / (1+(i:ℝ)))]
  simpa using (mul_le_mul_of_nonneg_left
    (sub_le_self (1:ℝ) (by positivity : 0 ≤ 1 / (1+(n:ℝ)))) (by norm_num : (0:ℝ) ≤ 2))

variable [CompleteSpace H]

def Compose.integrated (D : ℝ → Op H) (E : ℝ) (j : ℕ) : Test →ₗ[ℂ] Op H where
  toFun f := ∫ x, f x • orbitBand B D E j x
  map_add' f g := by
    simp only [SchwartzMap.add_apply,add_smul]
    exact integral_add (band_integrable B D E j f) (band_integrable B D E j g)
  map_smul' c f := by
    simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
    exact integral_smul _ _

omit [CompleteSpace H] in
private theorem unscaled (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (hE : 0 < E) (j : ℕ) : ‖D6.scaled D E (1+(j:ℝ))‖ ≤
      ((E^5)⁻¹ * K * (1+E)^p) * (1+(j:ℝ)+0)^p := by
  rw [D6.scaled,norm_smul (↑((E^5)⁻¹) : ℂ) (D ((1+(j:ℝ))*E)),Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (E^5)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (poly _ (by positivity)) (by positivity)).trans ?_
  rw [← mul_assoc,mul_assoc _ ((1+E)^p),← mul_pow,add_zero]
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem Compose.band_series (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (hE : 0 < E) (f : Test) : Summable (fun j => integrated B D E j f) := by
  let C := (E^5)⁻¹ * K * (1+E)^p
  let M := (3^(p+2) * weightIntegral vol * C) * blockTest vol clockDir (p+2) f
  apply Summable.of_norm_bounded (g := fun j : ℕ => M * (1/(1+(j:ℝ))^2))
    (weight_series.mul_left M)
  intro j
  have h := unit_smear vol f (p+2) p (C := C) (slice_unit S hE j)
    (show UnitInterval (slice_generator S E 0) 0 by simpa using slice_unit S hE 0)
    (orbit_cont B D E j) (fun x => (orbit_norm B D E j x).trans (unscaled hk poly hE j))
    (orbit_deriv B D hE j)
  simp only [add_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h
  refine h.trans (le_of_eq ?_)
  unfold M
  rw [pow_add (1+(j:ℝ)) p 2]
  field_simp
  ring

def Compose.fullColumn (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (E : ℝ) : Test →ₗ[ℂ] Op H :=
  if hE : 0 < E then
    { toFun := fun f => ∑' j, integrated B D E j f
      map_add' := by
        intro f g
        simp only [map_add]
        exact (band_series B hk poly hE f).tsum_add (band_series B hk poly hE g)
      map_smul' := by
        intro z f
        simp only [map_smul,RingHom.id_apply]
        exact (band_series B hk poly hE f).tsum_const_smul z }
  else 0

theorem Compose.series_limit (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (hE : 0 < E) (f : Test) : Tendsto
      (fun n => ∑ j ∈ Finset.range n, integrated B D E j f) atTop
      (𝓝 (fullColumn B hk poly E f)) := by
  rw [fullColumn,dif_pos hE]
  exact (band_series B hk poly hE f).hasSum.tendsto_sum_nat

theorem Compose.vector_limit (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (hE : 0 < E) (f : Test) (v : H) : Tendsto
      (fun n => ∑ j ∈ Finset.range n, integrated B D E j f v) atTop
      (𝓝 (fullColumn B hk poly E f v)) := by
  have h := ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp
    (series_limit B hk poly hE f)
  simpa only [Function.comp_def,map_sum,ContinuousLinearMap.apply_apply] using h

theorem Compose.column_of_agreement (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (fixed : ∀ x, S.U x Ω = Ω) {A : ℝ → Op H} (same : ∀ t, 0 < t → A t = D t) :
    D6.Column A Ω (fullColumn B hk poly) := by
  refine ⟨clockDir,?_⟩
  filter_upwards [self_mem_nhdsWithin] with E (hE : 0 < E)
  refine ⟨fun j f => integrated B D E j f,vector_limit B hk poly hE,fun j => ?_⟩
  refine ⟨lhsBand B E j,rhsBand B E,slice_generator S E j,slice_generator S E 0,
    slice_unit S hE j,by simpa using slice_unit S hE 0,lhs_cont B E j,rhs_cont B E,
    lhs_contract B E j,rhs_contract B E,rhs_ground B hE fixed,lhs_deriv B hE j,rhs_deriv B hE,?_⟩
  intro f
  have he : A ((1+(j:ℝ))*E) = D ((1+(j:ℝ))*E) := same _ (by positivity)
  simp only [D6.scaled,he]
  rfl

theorem Compose.both_columns (hk : 0 ≤ K) (poly : ∀ b, 0 < b → ‖D b‖ ≤ K * (1+b)^p)
    (fixed : ∀ x, S.U x Ω = Ω) (real : ∀ t, 0 < t → ContinuousLinearMap.adjoint (D t) = D t) :
    D6.Column D Ω (fullColumn B hk poly) ∧
    D6.Column (fun t => ContinuousLinearMap.adjoint (D t)) Ω (fullColumn B hk poly) :=
  ⟨column_of_agreement B hk poly fixed (fun _ _ => rfl),column_of_agreement B hk poly fixed real⟩

#print axioms XuGap.Compose.band_integrable
#print axioms XuGap.Compose.band_series
#print axioms XuGap.Compose.series_limit
#print axioms XuGap.Compose.vector_limit
#print axioms XuGap.Compose.column_of_agreement
#print axioms XuGap.Compose.both_columns
end XuGap
