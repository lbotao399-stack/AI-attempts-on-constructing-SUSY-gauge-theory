import LinkSigns
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! SU(2) support of the corrected convolution weight in the fundamental
operator norm. Each unordered face occurs once in the gauge product.
The finite gauge law is gauge_weight.md §1 under overlap_adjoint_20261205
at 2132234d97c878a75827fbc268fe8642d228f42d, with the binary corrections
of overlap_d11_nonexact_center_flux_20261226/anchors.md. All β ≥ 0 are
covered. The support argument also holds algebraically at other real β.
No massless Majorana denominator is evaluated here. -/

set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport

variable {N : Side}

def corrected (B : Site N → Axis → Axis → Bool) (U : Bkg N)
    (x : Site N) (i j : Axis) : E :=
  if B x i j then central * travel U x (square i j) else travel U x (square i j)

def FundamentalCap (B : Site N → Axis → Axis → Bool) (U : Bkg N) : Prop :=
  ∀ x i j, i ≠ j → ‖fund (corrected B U x i j) - 1‖ ≤ (1/120 : ℝ)

/-- The orientation reversal of a binary two-cochain fixes its value. -/
def SymmetricFaces (B : Site N → Axis → Axis → Bool) : Prop :=
  ∀ x i j, B x i j = B x j i

def Witness (g : E) : Prop :=
  ∃ V : E, ‖1 - fund V‖ < (1/240 : ℝ) ∧ ‖1 - fund (g⁻¹ * V)‖ < (1/240 : ℝ)

def WitnessDomain (B : Site N → Axis → Axis → Bool) : Set (Bkg N) :=
  {U | ∀ x i j, i < j → Witness (corrected B U x i j)}

theorem witness_lt (g : E) (hg : Witness g) :
    ‖fund g - 1‖ < (1/120 : ℝ) := by
  obtain ⟨V,hV,hgV⟩ := hg
  have eq : fund g - fund V = fund g * (1 - fund (g⁻¹ * V)) := by
    rw [mul_sub,mul_one,← fund_mul,mul_inv_cancel_left]
  have same : ‖fund g - fund V‖ = ‖1 - fund (g⁻¹ * V)‖ := by
    rw [eq]
    exact CStarRing.norm_coe_unitary_mul ⟨_,fund_U g⟩ _
  refine (norm_sub_le_norm_sub_add_norm_sub (fund g) (fund V) 1).trans_lt ?_
  rw [same,norm_sub_rev (fund V) 1]
  exact (add_lt_add hgV hV).trans_eq (by norm_num)

theorem fund_central : fund central = -1 := by
  change Matrix.diagonal (fun _ : F => z) = -(1 : Op F)
  ext i j
  simp only [Matrix.diagonal_apply,z,Matrix.neg_apply,Matrix.one_apply]
  split <;> simp

theorem corrected_reverse (B : Site N → Axis → Axis → Bool) (sym : SymmetricFaces B)
    (U : Bkg N) (x : Site N) (i j : Axis) :
    fund (corrected B U x j i) = star (fund (corrected B U x i j)) := by
  have flip : travel U x (square j i) = (travel U x (square i j))⁻¹ := by
    have e := travel_reverse (square i j) U x
    rw [square_stop] at e
    exact e
  unfold corrected
  rw [sym x j i, flip]
  split
  · rw [fund_mul,fund_mul,fund_central,neg_one_mul,neg_one_mul,star_neg,fund_inv]
  · exact fund_inv _

theorem all_faces_lt (B : Site N → Axis → Axis → Bool) (sym : SymmetricFaces B)
    (U : Bkg N) (h : U ∈ WitnessDomain B) (x : Site N) (i j : Axis) (hne : i ≠ j) :
    ‖fund (corrected B U x i j) - 1‖ < (1/120 : ℝ) := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact witness_lt _ (h x i j lt)
  have e : fund (corrected B U x i j) - 1 = star (fund (corrected B U x j i) - 1) := by
    rw [corrected_reverse B sym U x j i,star_sub,star_one]
  rw [e,norm_star]
  exact witness_lt _ (h x j i gt)

theorem travel_continuous (x : Site N) (w : Walk) :
    Continuous (fun U : Bkg N => travel U x w) := by
  induction w generalizing x with
  | nil => exact continuous_const
  | cons a w ih =>
    refine Continuous.mul ?_ (ih (x+a.vec))
    unfold Step.read
    by_cases ha : a.neg = true
    · simp only [ha,if_true]
      exact (continuous_apply _).inv
    · simp only [ha]
      exact continuous_apply _

theorem corrected_continuous (B : Site N → Axis → Axis → Bool)
    (x : Site N) (i j : Axis) :
    Continuous (fun U : Bkg N => corrected B U x i j) := by
  unfold corrected
  by_cases h : B x i j = true
  · simp only [h,if_true]
    exact continuous_const.mul (travel_continuous _ _)
  · simp only [h]
    exact travel_continuous _ _

theorem witness_closure_cap (B : Site N → Axis → Axis → Bool) (sym : SymmetricFaces B)
    (U : Bkg N) (h : U ∈ closure (WitnessDomain B)) : FundamentalCap B U := by
  intro x i j hij
  have hc : Continuous (fun V : Bkg N => ‖fund (corrected B V x i j) - 1‖) :=
    ((fund_cont.comp (corrected_continuous B x i j)).sub continuous_const).norm
  have closed := isClosed_le hc (continuous_const (y := (1/120 : ℝ)))
  exact closure_minimal (fun V hv => (all_faces_lt B sym V hv x i j hij).le) closed h

/-- The determinant-one condition identifies the adjugate with the adjoint. -/
theorem fund_adjugate (g : E) : (fund g).adjugate = star (fund g) := by
  calc
    _ = (fund g).adjugate * fund g * star (fund g) := by
      rw [mul_assoc,(fund_U g).2,mul_one]
    _ = _ := by rw [Matrix.adjugate_mul,fund_det,one_smul,one_mul]

theorem fund_add_star (g : E) :
    fund g + star (fund g) = (fund g).trace • (1 : Op F) := by
  rw [← fund_adjugate,Matrix.adjugate_fin_two,Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem fund_trace_real (g : E) : ((fund g).trace.re : ℂ) = (fund g).trace := by
  have h := Matrix.ext_iff.mpr (fund_add_star g) 0 0
  simp only [Matrix.add_apply,Matrix.star_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one] at h
  apply Complex.ext
  · rfl
  · rw [← h]
    simp

/-- Norm here is L2 operator norm. The group representation's determinant
is used to obtain a scalar square, without an inequality in a different norm. -/
theorem fund_norm_sq (g : E) : ‖1 - fund g‖^2 = 2 - (fund g).trace.re := by
  have pos := (group.price_range g).1
  change 0 ≤ 1 - (fund g).trace.re / ((2 : ℕ) : ℝ) at pos
  norm_num at pos
  have hn : 0 ≤ 2 - (fund g).trace.re := by linarith
  have squareEq : star (1 - fund g) * (1 - fund g) =
      ((2 - (fund g).trace.re : ℝ) : ℂ) • (1 : Op F) := by
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,(fund_U g).1,
      Complex.ofReal_sub,Complex.ofReal_ofNat,fund_trace_real,sub_smul,← fund_add_star,two_smul]
    abel
  rw [sq,← CStarRing.norm_star_mul_self,squareEq,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg hn]

/-- The compact bump from the adjoint overlap gauge law, with ordinary trace. -/
def bump (g : E) : ℝ :=
  if (240:ℝ)^2 * (2 - (fund g).trace.re) < 1 then
    Real.exp (-1 / (1 - (240:ℝ)^2 * (2 - (fund g).trace.re))) else 0

def faceWeight (β : ℝ) (g : E) : ℝ :=
  Real.exp ((β/2) * (fund g).trace.re) *
    ∫ V : E, bump V * bump (g⁻¹ * V) ∂group.probHaar

/-- One factor per site and unordered pair, with the actual SU(2) Wilson
factor and probability-Haar convolution. No mass normalization enters. -/
def gaugeDensity (β : ℝ) (B : Site N → Axis → Axis → Bool) (U : Bkg N) : ℝ :=
  ∏ x : Site N, ∏ ij : {p : Axis × Axis // p.1 < p.2},
    faceWeight β (corrected B U x ij.val.1 ij.val.2)

theorem bump_lt (g : E) (h : bump g ≠ 0) :
    ‖1 - fund g‖ < (1/240 : ℝ) := by
  have ht : (240:ℝ)^2 * (2 - (fund g).trace.re) < 1 := by
    by_contra hge
    exact h (if_neg hge)
  rw [← fund_norm_sq] at ht
  nlinarith [sq_nonneg (‖1 - fund g‖ - (1/240 : ℝ))]

theorem face_witness (β : ℝ) (g : E) (h : faceWeight β g ≠ 0) :
    Witness g := by
  by_contra hn
  have zero : (fun V : E => bump V * bump (g⁻¹ * V)) = fun _ => (0:ℝ) := by
    funext V
    by_cases hV : bump V = 0
    · rw [hV,zero_mul]
    by_cases hw : bump (g⁻¹ * V) = 0
    · rw [hw,mul_zero]
    exact False.elim (hn ⟨V,bump_lt V hV,bump_lt _ hw⟩)
  apply h
  rw [faceWeight,zero,integral_zero,mul_zero]

theorem gauge_witness (β : ℝ) (B : Site N → Axis → Axis → Bool) (U : Bkg N)
    (h : gaugeDensity β B U ≠ 0) : U ∈ WitnessDomain B := by
  intro x i j hij
  unfold gaugeDensity at h
  have hx := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)
  exact face_witness β _ (Finset.prod_ne_zero_iff.mp hx ⟨(i,j),hij⟩ (Finset.mem_univ _))

theorem gauge_support_cap (β : ℝ) (B : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces B) (U : Bkg N) (h : U ∈ tsupport (gaugeDensity β B)) :
    FundamentalCap B U := by
  apply witness_closure_cap B sym U
  exact closure_mono (s := Function.support (gaugeDensity β B))
    (fun V hv => gauge_witness β B V (Function.mem_support.mp hv)) h

open Filter Topology

/-- Continuity at the cutoff needs no differentiability assumptions. -/
def taper (r : ℝ) : ℝ := if 0 < r then Real.exp (-1/r) else 0

theorem taper_bound (r : ℝ) : |taper r| ≤ |r| := by
  unfold taper
  split
  next hr =>
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos hr,neg_div,Real.exp_neg]
    apply inv_le_of_inv_le₀ hr
    rw [one_div]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  next => rw [abs_zero]; exact abs_nonneg _

theorem taper_cont : Continuous taper := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with h | hx | h
  · have e : taper =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with r hr
      exact if_neg (not_lt.mpr hr.le)
    exact continuousAt_const.congr e.symm
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε,he,?_⟩
    intro y hy
    rw [show taper 0 = 0 from if_neg (lt_irrefl _),Real.dist_eq,sub_zero]
    exact (taper_bound y).trans_lt (by simpa [Real.dist_eq] using hy)
  · have e : taper =ᶠ[𝓝 x] fun r => Real.exp (-1/r) := by
      filter_upwards [lt_mem_nhds h] with r hr
      exact if_pos hr
    exact ((continuousAt_const.div continuousAt_id h.ne').rexp).congr e.symm

theorem bump_cont : Continuous bump := by
  have e : bump = fun g => taper (1 - (240:ℝ)^2 * (2 - (fund g).trace.re)) := by
    funext g
    simp only [bump,taper,sub_pos]
  rw [e]
  exact taper_cont.comp (continuous_const.sub (continuous_const.mul
    (continuous_const.sub (Complex.continuous_re.comp fund_cont.matrix_trace))))

theorem bump_nonneg (g : E) : 0 ≤ bump g := by
  unfold bump
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem bump_pos (g : E) (h : ‖1 - fund g‖ < (1/240:ℝ)) : 0 < bump g := by
  have ht : (240:ℝ)^2 * (2 - (fund g).trace.re) < 1 := by
    rw [← fund_norm_sq]
    nlinarith [norm_nonneg (1 - fund g), mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 1/240) (norm_nonneg (1-fund g)))]
  rw [bump,if_pos ht]
  exact Real.exp_pos _

theorem witness_positive (β : ℝ) (g : E) (h : Witness g) : 0 < faceWeight β g := by
  obtain ⟨V,hV,hgV⟩ := h
  apply mul_pos (Real.exp_pos _)
  have hc : Continuous (fun w : E => bump w * bump (g⁻¹ * w)) :=
    bump_cont.mul (bump_cont.comp (continuous_const.mul continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero (x := V) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun w => mul_nonneg (bump_nonneg w) (bump_nonneg _))
    (mul_pos (bump_pos _ hV) (bump_pos _ hgV)).ne'

theorem faceWeight_cont (β : ℝ) : Continuous (faceWeight β) := by
  have hw : Continuous (fun g : E => ∫ V : E, bump V * bump (g⁻¹ * V) ∂group.probHaar) := by
    let f : E → E → ℝ := fun g V => bump V * bump (g⁻¹ * V)
    have hc : Continuous f.uncurry :=
      (bump_cont.comp continuous_snd).mul
        (bump_cont.comp (continuous_fst.inv.mul continuous_snd))
    simpa only [f,Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := group.probHaar) hc isCompact_univ)
  exact ((continuous_const.mul (Complex.continuous_re.comp fund_cont.matrix_trace)).rexp).mul hw

theorem gaugeDensity_cont (β : ℝ) (B : Site N → Axis → Axis → Bool) :
    Continuous (gaugeDensity β B) := by
  unfold gaugeDensity
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun ij _ => ?_
  exact (faceWeight_cont β).comp (corrected_continuous B x ij.val.1 ij.val.2)

theorem witness_density_pos (β : ℝ) (B : Site N → Axis → Axis → Bool)
    (U : Bkg N) (h : U ∈ WitnessDomain B) : 0 < gaugeDensity β B U := by
  unfold gaugeDensity
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun ij _ => ?_
  exact witness_positive β _ (h x _ _ ij.property)

theorem gauge_support (β : ℝ) (B : Site N → Axis → Axis → Bool) :
    Function.support (gaugeDensity β B) = WitnessDomain B := by
  ext U
  exact ⟨gauge_witness β B U, fun h => (witness_density_pos β B U h).ne'⟩

theorem gauge_closed_support (β : ℝ) (B : Site N → Axis → Axis → Bool) :
    tsupport (gaugeDensity β B) = closure (WitnessDomain B) :=
  congrArg closure (gauge_support β B)

theorem gauge_nonneg (β : ℝ) (B : Site N → Axis → Axis → Bool) :
    0 ≤ gaugeDensity β B := by
  intro U
  by_cases h : gaugeDensity β B U = 0
  · exact h.ge
  · exact (witness_density_pos β B U (gauge_witness β B U h)).le

/-- Independent probability Haar on every positively directed bond. -/
def linkHaar (N : Side) : Measure (Bkg N) :=
  Measure.pi (fun _ : Edge (Site N) => group.probHaar)

theorem gauge_integrable (β : ℝ) (B : Site N → Axis → Axis → Bool) :
    Integrable (gaugeDensity β B) (linkHaar N) := by
  unfold linkHaar
  exact (gaugeDensity_cont β B).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Existence of one field with witnesses suffices for strict positivity
of the pure gauge integral. No fermionic denominator enters this statement. -/
theorem gauge_integral_pos (β : ℝ) (B : Site N → Axis → Axis → Bool)
    (U : Bkg N) (h : U ∈ WitnessDomain B) :
    0 < ∫ V : Bkg N, gaugeDensity β B V ∂linkHaar N := by
  unfold linkHaar
  exact integral_pos_of_integrable_nonneg_nonzero (x := U) (gaugeDensity_cont β B)
    (gauge_integrable β B) (gauge_nonneg β B) (witness_density_pos β B U h).ne'

theorem trivial_witness (N : Side) :
    (1 : Bkg N) ∈ WitnessDomain (fun _ _ _ => false) := by
  intro x i j _
  have sq : travel (1 : Bkg N) x (square i j) = 1 := by
    simp [square,travel]
  refine ⟨1,?_,?_⟩
  · rw [fund_one,sub_self,norm_zero]
    norm_num
  · simp only [corrected,Bool.false_eq_true,if_false,sq,inv_one,one_mul,
      fund_one,sub_self,norm_zero]
    norm_num

theorem untwisted_gauge_integral_pos (β : ℝ) (N : Side) :
    0 < ∫ V : Bkg N, gaugeDensity β (fun _ _ _ => false) V ∂linkHaar N :=
  gauge_integral_pos β _ _ (trivial_witness N)

/-- The topological support used above coincides with the points whose
every open neighborhood has positive unnormalized gauge mass. -/
theorem gauge_neighborhood_iff (β : ℝ) (B : Site N → Axis → Axis → Bool) (U : Bkg N) :
    U ∈ tsupport (gaugeDensity β B) ↔
    ∀ O : Set (Bkg N), IsOpen O → U ∈ O →
      0 < ∫ V in O, gaugeDensity β B V ∂linkHaar N := by
  have ho := (gaugeDensity_cont β B).isOpen_support
  have hpos (O : Set (Bkg N)) (hO : IsOpen O) :
      (0 < ∫ V in O, gaugeDensity β B V ∂linkHaar N) ↔
        (O ∩ Function.support (gaugeDensity β B)).Nonempty := by
    have hi : Integrable (gaugeDensity β B) ((linkHaar N).restrict O) :=
      (gauge_integrable β B).integrableOn
    rw [integral_pos_iff_support_of_nonneg (gauge_nonneg β B) hi,
      Measure.restrict_apply ho.measurableSet,Set.inter_comm]
    unfold linkHaar
    exact (hO.inter ho).measure_pos_iff _
  change U ∈ closure (Function.support (gaugeDensity β B)) ↔ _
  rw [mem_closure_iff]
  exact ⟨fun h O hO hu => (hpos O hO).mpr (h O hO hu),
         fun h O hO hu => (hpos O hO).mp (h O hO hu)⟩

theorem corrected_sign (B : Site N → Axis → Axis → Bool) (U : Bkg N)
    (x : Site N) (i j : Axis) :
    fund (corrected B U x i j) =
      if B x i j then -fund (travel U x (square i j)) else fund (travel U x (square i j)) := by
  unfold corrected
  split
  · rw [fund_mul,fund_central,neg_one_mul]
  · rfl

theorem opposite_caps (A : Op F) (h : ‖A - 1‖ ≤ (1/120:ℝ))
    (h' : ‖-A - 1‖ ≤ (1/120:ℝ)) : False := by
  have bound := (norm_add_le (A-1) (-A-1)).trans (add_le_add h h')
  have eq : A-1 + (-A-1) = -((2:ℝ) • (1 : Op F)) := by
    rw [two_smul]
    abel
  rw [eq,norm_neg,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    at bound
  norm_num at bound

/-- Distinct face signs exclude a common field in these coordinates. This
also holds for distinct cohomologous representatives. A link change of
variables can still identify their integrals. -/
theorem gauge_support_disjoint (β γ : ℝ) (B D : Site N → Axis → Axis → Bool)
    (hb : SymmetricFaces B) (hd : SymmetricFaces D)
    (x : Site N) (i j : Axis) (ij : i ≠ j) (diff : B x i j ≠ D x i j) :
    Disjoint (tsupport (gaugeDensity β B)) (tsupport (gaugeDensity γ D)) := by
  apply Set.disjoint_left.mpr
  intro U hU hV
  have h := gauge_support_cap β B hb U hU x i j ij
  have k := gauge_support_cap γ D hd U hV x i j ij
  have eq : fund (corrected D U x i j) = -fund (corrected B U x i j) := by
    rw [corrected_sign,corrected_sign]
    cases b : B x i j <;> cases d : D x i j <;> simp [b,d] at diff ⊢
  rw [eq] at k
  exact opposite_caps _ h k

#print axioms witness_lt
#print axioms fund_central
#print axioms corrected_reverse
#print axioms all_faces_lt
#print axioms travel_continuous
#print axioms corrected_continuous
#print axioms witness_closure_cap
#print axioms fund_adjugate
#print axioms fund_add_star
#print axioms fund_trace_real
#print axioms fund_norm_sq
#print axioms bump_lt
#print axioms face_witness
#print axioms gauge_witness
#print axioms gauge_support_cap
#print axioms taper_bound
#print axioms taper_cont
#print axioms bump_cont
#print axioms bump_nonneg
#print axioms bump_pos
#print axioms witness_positive
#print axioms faceWeight_cont
#print axioms gaugeDensity_cont
#print axioms witness_density_pos
#print axioms gauge_support
#print axioms gauge_closed_support
#print axioms gauge_nonneg
#print axioms gauge_integrable
#print axioms gauge_integral_pos
#print axioms trivial_witness
#print axioms untwisted_gauge_integral_pos
#print axioms gauge_neighborhood_iff
#print axioms corrected_sign
#print axioms opposite_caps
#print axioms gauge_support_disjoint
end Actual1655.Transport
