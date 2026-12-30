import Paper.FixedIndex
import Paper.Step24

/-! # A positive-type cutoff for the actual Wilson family

We give two constructions. The Haar autocorrelation has positive Gram matrices.
The smooth trace bump witnesses a single cutoff for Steps 3, 4, 11 and 24 at all
volumes of the index family. Smooth extension of the autocorrelation as a function
of the trace is proved separately in paper/cutoff.md. -/

namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder ContDiff
noncomputable section

namespace Wilson
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

/-- A nonzero Wilson weight controls either orientation, although it counts each square once. -/
lemma plaquettes {r : ℝ} (hc : ∀ g : SU2, c g ≠ 0 → ‖g.val-1‖ ≤ r) (U : GaugeField N) (hw : wilsonWeight β c U ≠ 0)
    (x : Lattice N) (i j : Fin 4) (hij : i ≠ j) : ‖(plaquette U x i j).val-1‖ ≤ r := by
  have lt (i j : Fin 4) (hij : i < j) : ‖(plaquette U x i j).val-1‖ ≤ r := by
    apply hc
    have h := Finset.prod_ne_zero_iff.mp hw (x,i,j) (Finset.mem_univ _)
    simp only [hij, if_true] at h
    exact (mul_ne_zero_iff.mp h).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt i j h
  · change size (plaquette U x i j) ≤ r
    rw [plaquette_flip,size_inv]
    exact lt j i h

open MeasureTheory

/-- On SU(2), the squared operator distance is the smooth function 2 minus the real trace. -/
def bump (r : ℝ) (g : SU2) : ℝ :=
  Real.smoothTransition ((r/2)^2 - ‖g.val-1‖^2)

lemma bump_continuous (r : ℝ) : Continuous (bump r) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub
    ((continuous_subtype_val.sub continuous_const).norm.pow 2))

lemma bump_conj (r : ℝ) (g h : SU2) : bump r (h*g*h⁻¹) = bump r g := by
  simp only [bump,show ‖(h*g*h⁻¹).val-1‖ = ‖g.val-1‖ from size_conj g h]

/-- Haar autocorrelation of two translates of the same nonnegative function. -/
def collar (r : ℝ) (g : SU2) : ℝ := ∫ x, bump r x * bump r (g⁻¹*x) ∂haar

lemma collar_continuous (r : ℝ) : Continuous (collar r) := by
  let f : SU2 → SU2 → ℝ := fun g x => bump r x * bump r (g⁻¹*x)
  have h : Continuous f.uncurry := (bump_continuous r |>.comp continuous_snd).mul
    ((bump_continuous r).comp ((continuous_fst.inv).mul continuous_snd))
  change Continuous (fun g => ∫ x, f g x ∂haar)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=haar) (f:=f) h isCompact_univ)

lemma collar_one {r : ℝ} (hr : 0 < r) : 0 < collar r 1 := by
  have h : 0 < bump r 1 := by
    apply Real.smoothTransition.pos_of_pos
    change 0 < (r/2)^2 - ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)-1‖^2
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    positivity
  simp only [collar,inv_one,one_mul]
  exact ((bump_continuous r).mul (bump_continuous r)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => mul_self_nonneg _) (mul_pos h h).ne'

lemma collar_conj (r : ℝ) (g h : SU2) : collar r (h*g*h⁻¹) = collar r g := by
  unfold collar
  rw [← integral_mul_left_eq_self (μ:=haar) _ h]
  rw [← (haar_right h⁻¹).integral_comp (Homeomorph.mulRight h⁻¹).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc h x h⁻¹,bump_conj,
    show (h*g*h⁻¹)⁻¹*(h*x*h⁻¹) = h*(g⁻¹*x)*h⁻¹ by group,bump_conj]

lemma collar_small {r : ℝ} (hr : 0 < r) (g : SU2) (h : collar r g ≠ 0) : ‖g.val-1‖ < r := by
  by_contra! hbig
  apply h
  have hv (x : SU2) (hx : r/2 ≤ ‖x.val-1‖) : bump r x = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) hx 2))
  have zero : (fun x : SU2 => bump r x * bump r (g⁻¹*x)) = fun _ => 0 := by
    funext x
    rcases le_or_gt (r/2) ‖x.val-1‖ with hx|hx
    · rw [hv x hx,zero_mul]
    have d := size_mul x ((g⁻¹*x)⁻¹)
    rw [size_inv,show x*(g⁻¹*x)⁻¹ = g by group] at d
    unfold size at d
    rw [hv (g⁻¹*x) (by linarith only [hbig,hx,d]),mul_zero]
  unfold collar
  rw [zero,integral_zero]

lemma collar_nonneg (r : ℝ) (g : SU2) : 0 ≤ collar r g :=
  integral_nonneg fun _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The kernel matrix of the cutoff is a Gram matrix of translated bumps. -/
lemma collar_gram (r : ℝ) (g h : SU2) :
    collar r (g⁻¹*h) = ∫ x, bump r (g⁻¹*x) * bump r (h⁻¹*x) ∂haar := by
  unfold collar
  rw [← integral_mul_left_eq_self (μ:=haar) (fun x => bump r (g⁻¹*x) * bump r (h⁻¹*x)) g]
  simp only [inv_mul_cancel_left,_root_.mul_inv_rev,inv_inv,mul_assoc]

/-- Positive type, for arbitrary complex coefficients and any finite list of group elements. -/
theorem collar_positive (r : ℝ) {ι : Type} [Fintype ι] (g : ι → SU2) (z : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (z i) * z j * (collar r ((g i)⁻¹ * g j) : ℂ) := by
  let F : ι → SU2 → ℂ := fun i x => z i * (bump r ((g i)⁻¹*x) : ℂ)
  have hF (i) : Continuous (F i) := continuous_const.mul (Complex.continuous_ofReal.comp
    ((bump_continuous r).comp (continuous_const.mul continuous_id)))
  have h (i j) : Continuous fun x => star (F i x) * F j x := (hF i).star.mul (hF j)
  have one (i j) : star (z i) * z j * (collar r ((g i)⁻¹ * g j) : ℂ) =
      ∫ x, star (F i x) * F j x ∂haar := by
    rw [collar_gram,← integral_complex_ofReal,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F,Complex.ofReal_mul,star_mul',Complex.star_def,Complex.conj_ofReal]
    ring
  simp_rw [one]
  have row (i) : ∑ j, (∫ x, star (F i x) * F j x ∂haar) =
      ∫ x, ∑ j, star (F i x) * F j x ∂haar :=
    (integral_finsetSum _ (fun j _ => (h i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm
  simp_rw [row]
  have rows (i) : Continuous fun x => ∑ j, star (F i x) * F j x :=
    continuous_finsetSum _ fun j _ => h i j
  rw [← integral_finsetSum _ (fun i _ => (rows i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have gram (x : SU2) : (∑ i, ∑ j, star (F i x) * F j x) = ((‖∑ i, F i x‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow,← Complex.conj_mul',map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,Complex.star_def]
  simp_rw [gram]
  rw [integral_complex_ofReal]
  exact_mod_cast (show 0 ≤ ∫ x, ‖∑ i, F i x‖^2 ∂haar from integral_nonneg fun _ => sq_nonneg _)

/-- Smooth cutoffs exist with support inside any positive cap. -/
theorem tiny_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ c : SU2 → ℝ, IsCutoff c ∧ ∀ g, c g ≠ 0 → ‖g.val-1‖ < ε := by
  let r := min ε (1/1000)
  have hr : 0 < r := lt_min hε (by norm_num)
  let k : ℝ → ℝ := fun t => expNegInvGlue (t-2+r^2)
  let c := fun g : SU2 => k (trace g.val).re
  have sk : ContDiff ℝ ∞ k := (expNegInvGlue.contDiff (n:=⊤)).comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)
  have small (g : SU2) (n : c g ≠ 0) : ‖g.val-1‖ < r := by
    have p : 0 < (trace g.val).re-2+r^2 := by
      by_contra h
      exact n (expNegInvGlue.zero_of_nonpos (not_lt.mp h))
    have s := size_trace g
    have u : (trace g.val).re ≤ 2 := by
      have b : ∀ i, ‖g.val i i‖ ≤ 1 := fun i =>
        entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
      rw [trace_fin_two,add_re]
      linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
    rw [abs_of_nonneg (by linarith)] at s
    nlinarith [norm_nonneg (g.val-1)]
  refine ⟨c,⟨⟨k,sk,fun _ => rfl⟩,fun _ => expNegInvGlue.nonneg _,?_,
    fun g n => (small g n).le.trans (min_le_right _ _)⟩,
    fun g n => (small g n).trans_le (min_le_left _ _)⟩
  apply expNegInvGlue.pos_of_pos
  change 0 < (trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re-2+r^2
  rw [trace_one]
  norm_num
  positivity

/-- Refining any number of times preserves divisibility by the same 2B. -/
lemma fine_index (M B : ℕ+) (k : ℕ) : fine (M*2*B) k = fine M k*2*B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fine,fine,ih]
    ac_rfl

/-- The plaquette bound persists on the closed support, including zeros of the weight. -/
theorem support_below {δ : ℝ} (small : ∀ g : SU2, c g ≠ 0 → ‖g.val-1‖ ≤ δ)
    {U : GaugeField N} (hU : U ∈ tsupport (wilsonWeight β c)) :
    ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ δ := by
  intro x i j hij
  have closed : IsClosed {V : GaugeField N | ‖(plaquette V x i j).val-1‖ ≤ δ} :=
    isClosed_le ((continuous_subtype_val.comp (plaquette_continuous x i j)).sub
      continuous_const).norm continuous_const
  exact closure_minimal (fun W hw => plaquettes small W hw x i j hij) closed hU

/-- For any requested radius one fixed smooth cutoff works at all couplings,
all periods of the index family and all numbers of steps. The quarter rotation
acts on the averaged gluino. The index conclusion includes the support boundary. -/
theorem index_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, ∃ hc : IsCutoff c,
      (∀ g, c g ≠ 0 → ‖g.val-1‖ < δ) ∧
      ∀ (M : ℕ+) (k : ℕ) (β : ℝ),
        let n := fine (M*2*B) k
        (∀ (cut : Lattice n) (U : GaugeField (n*2)), U ∈ tsupport (wilsonWeight β c) →
          Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j) ∧
        ((original (opposite n) (wilsonFamily n β hc)).blocks k).Chiral ∧
        ∀ (x : Lattice n) (u : Bool), expectation β c (fun U => latticeField x U (.bilinear u)) = 0 := by
  obtain ⟨B₀,threshold⟩ := index_multiple
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,hε,hindex⟩ := threshold B hB
  obtain ⟨c,hc,small⟩ := tiny_cutoff (lt_min hε hδ)
  refine ⟨c,hc,fun g n => (small g n).trans_le (min_le_right _ _),fun M k β => ?_⟩
  have I : ∀ (n : ℕ+), n = fine M k*2*B → ∀ (cut : Lattice n) (U : GaugeField (n*2)),
      U ∈ tsupport (wilsonWeight β c) → Regular (fermionLinks U) ∧
        ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j := by
    rintro _ rfl cut U hw
    exact hindex _ cut U (support_below (fun g h => (small g h).le.trans (min_le_left _ _)) hw)
  intro n
  have i := I n (fine_index M B k)
  refine ⟨i,blocks_chiral k _ (original_chiral _ _ fun U hU => (i _ U (subset_closure hU)).2),fun x u => ?_⟩
  unfold expectation
  apply div_eq_zero_iff.mpr
  left
  unfold latticeIntegral
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  by_cases d : wilsonWeight β c U = 0
  · simp [d]
  obtain ⟨r,j,q⟩ := i (opposite n) U (subset_closure d)
  change (wilsonWeight β c U : ℂ) * berezin (gaussian
    (onSpin chargeConj * overlap (opposite n) (fermionLinks U)) * latticeField x U (.bilinear u)) = 0
  rw [bilinear_vanishes _ _ r q U x u,mul_zero]

end Wilson
end
end Paper
