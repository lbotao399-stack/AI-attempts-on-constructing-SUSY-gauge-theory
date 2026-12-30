import Recon.Compose.Points
import Recon.Proof.Insertion
import LatticeGap.Checks.Radial

/-! # The node `NearContinue`

`G s x' = ∫ ∏ f_j(y_j) B(p s x', euclid y) dy` is holomorphic for `|im s| < δ'`, where `p s x'` is the point at the time `s + iτ`. The hypothesis says
`w = G` at real `s`, so `w = G` in the strip. At `s = i(x₀ - τ)` the point is Euclidean. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace Near

/-- The first point at the complex time `s + iτ`. -/
def pt (τ : ℝ) (s : ℂ) (a : Fin 3 → ℝ) : Fin 4 → ℂ := Fin.cons (s + τ * I) fun i => (a i : ℂ)

theorem up_eq (τ : ℝ) (x : E4) : up τ x = pt τ (x 0) fun j => x j.succ := by
  funext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [up, pt, Fin.succ_ne_zero]

theorem euclid_cons {k : ℕ} (x : E4) (y : Fin k → E4) (τ : ℝ) :
    euclid (Fin.cons x y : Fin (k + 1) → E4) = Fin.cons (pt τ ((x 0 - τ : ℝ) * I) fun j => x j.succ) (euclid y) := by
  funext j μ
  refine Fin.cases ?_ (fun i => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) μ
    · simp [euclid, pt]; ring
    · simp [euclid, pt, Fin.succ_ne_zero]
  · simp [euclid]

/-- Only the imaginary parts matter in the tube. -/
theorem tubeP_congr {k : ℕ} {z z' : Fin k → Fin 4 → ℂ} (h : ∀ j μ, (z j μ).im = (z' j μ).im) (hz : z ∈ tubeP k) : z' ∈ tubeP k := by
  have e (j : Fin (k + 1)) (μ) : ((Fin.cons 0 z' : Fin (k + 1) → Fin 4 → ℂ) j μ).im = ((Fin.cons 0 z : Fin (k + 1) → Fin 4 → ℂ) j μ).im := by
    refine Fin.cases rfl (fun i => ?_) j
    simpa using (h i μ).symm
  intro i j ij
  simpa only [Complex.sub_im, e] using hz i j ij

theorem pt_mem {k : ℕ} {τ : ℝ} {s : ℂ} (a : Fin 3 → ℝ) {y : Fin k → E4} (h0 : 0 < s.im + τ) (hy : ∀ i j, i < j → y i 0 < y j 0)
    (h1 : ∀ j, s.im + τ < y j 0) : (Fin.cons (pt τ s a) (euclid y) : Fin (k + 1) → Fin 4 → ℂ) ∈ tubeP (k + 1) := by
  let x : E4 := EuclideanSpace.single 0 (s.im + τ)
  have x0 : x 0 = s.im + τ := by simp [x]
  have m : (Fin.cons x y : Fin (k + 1) → E4) ∈ later (k + 1) := by
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · refine Fin.cases (fun ij => absurd ij (Fin.not_lt_zero _)) (fun j => ?_) j
      refine Fin.cases (fun _ => ?_) (fun i ij => ?_) i
      · simpa [x0] using h1 j
      · simpa using hy i j (Fin.succ_lt_succ_iff.mp ij)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [x0] using h0
      · simpa using h0.trans (h1 j)
  refine tubeP_congr (fun j μ => ?_) (euclid_memP m)
  refine Fin.cases ?_ (fun i => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) μ
    · simp [euclid, pt, x0]
    · simp [euclid, pt, Fin.succ_ne_zero]
  · simp [euclid]

theorem pt_continuous (k : ℕ) (τ : ℝ) :
    Continuous fun p : (Fin k → E4) × ℂ × (Fin 3 → ℝ) => (Fin.cons (pt τ p.2.1 p.2.2) (euclid p.1) : Fin (k + 1) → Fin 4 → ℂ) := by
  refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
  · refine continuous_pi fun μ => Fin.cases ?_ (fun i => ?_) μ
    · simp only [Fin.cons_zero, pt]; fun_prop
    · simp only [Fin.cons_zero, Fin.cons_succ, pt]; fun_prop
  · simp only [Fin.cons_succ]
    exact (continuous_apply i).comp (euclid_continuous.comp continuous_fst)

theorem pt_differentiable {k : ℕ} (τ : ℝ) (a : Fin 3 → ℝ) (u : Fin k → Fin 4 → ℂ) :
    Differentiable ℂ fun s : ℂ => (Fin.cons (pt τ s a) u : Fin (k + 1) → Fin 4 → ℂ) := by
  refine differentiable_pi.mpr fun j => Fin.cases ?_ (fun i => ?_) j
  · refine differentiable_pi.mpr fun μ => Fin.cases ?_ (fun i => ?_) μ
    · simp only [Fin.cons_zero, pt]; fun_prop
    · simp only [Fin.cons_zero, Fin.cons_succ, pt]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

/-- The later supports have a distance from the time `τ`. -/
theorem gap {k : ℕ} {f : Fin k → Test} (c : ∀ j, HasCompactSupport (f j)) {τ : ℝ} (h : ∀ j, ∀ x ∈ tsupport (f j), τ < x 0) :
    ∃ m > 0, ∀ j, ∀ x ∈ tsupport (f j), τ + m < x 0 := by
  have one (j : Fin k) : ∃ m > 0, ∀ x ∈ tsupport (f j), τ + m < x 0 := by
    by_cases ne : (tsupport (f j)).Nonempty
    · obtain ⟨x, hx, hm⟩ := (c j).isCompact.exists_isMinOn ne (f := fun x : E4 => x 0) (by fun_prop)
      refine ⟨(x 0 - τ) / 2, by linarith [h j x hx], fun y hy => ?_⟩
      have : x 0 ≤ y 0 := hm hy
      linarith [h j x hx]
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ ne⟩
  choose m m0 hm using one
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ j, r ≤ m j := by
    by_cases e : Nonempty (Fin k)
    · obtain ⟨i, hi⟩ := Finite.exists_min m
      exact ⟨m i, m0 i, hi⟩
    · exact ⟨1, one_pos, fun j => absurd ⟨j⟩ e⟩
  exact ⟨r, r0, fun j x hx => (add_le_add_left (hr j) τ).trans_lt (hm j x hx)⟩

/-- Two continuous functions with the same integrals against test functions are equal. -/
theorem eq_of_tests {u v : E4 → ℂ} (cu : Continuous u) (cv : Continuous v)
    (h : ∀ f : Test, HasCompactSupport f → ∫ x, f x * u x = ∫ x, f x * v x) : u = v := by
  have c := cu.sub cv
  have z := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (c.locallyIntegrable) fun g gd gs => by
    let f : Test := HasCompactSupport.toSchwartzMap (f := fun x => ((g x : ℝ) : ℂ)) (gs.comp_left (g := Complex.ofReal) rfl)
      (Complex.ofRealCLM.contDiff.comp gd)
    have fs : HasCompactSupport f := gs.comp_left (g := Complex.ofReal) rfl
    have i {u : E4 → ℂ} (cu : Continuous u) : Integrable fun x => f x * u x :=
      (f.continuous.mul cu).integrable_of_hasCompactSupport fs.mul_right
    have := h f fs
    rw [← sub_eq_zero, ← integral_sub (i cu) (i cv)] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (g x) • (u x - v x) = (g x : ℂ) * u x - (g x : ℂ) * v x
    rw [Complex.real_smul]; ring
  have := (c.ae_eq_iff_eq volume continuous_const).mp z
  exact funext fun x => sub_eq_zero.mp (congrFun this x)

/-- Two holomorphic functions in a strip around the real axis that agree on the axis are equal. -/
theorem strip {δ : ℝ} (d0 : 0 < δ) {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u {z | |z.im| < δ}) (hv : DifferentiableOn ℂ v {z | |z.im| < δ})
    (h : ∀ t : ℝ, u t = v t) {z : ℂ} (hz : |z.im| < δ) : u z = v z := by
  have o : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have c : IsPreconnected {z : ℂ | |z.im| < δ} := by
    have : {z : ℂ | |z.im| < δ} = Complex.imLm ⁻¹' Set.Ioo (-δ) δ := by ext z; simp [abs_lt]
    rw [this]
    exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected
  refine sub_eq_zero.mp (((hu.sub hv).analyticOnNhd o).eqOn_zero_of_preconnected_of_frequently_eq_zero c (z₀ := 0) (by simpa using d0) ?_ hz)
  have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs⟩
  exact t.frequently (Eventually.of_forall fun s => by simp [h s]).frequently

end Near

open Near

theorem nearContinue : NearContinue := by
  intro k B cB dB f tf τ t0 ht δ d0 w cw dw hw
  obtain ⟨m, m0, hm⟩ := gap tf.1 ht
  set δ' := min δ (min τ m) with hδ
  have dm : δ' ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have dt : δ' ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have d1 : 0 < δ' := lt_min d0 (lt_min t0 m0)
  have dd : δ' ≤ δ := min_le_left _ _
  -- the compact support of the later functions
  let K : Set (Fin k → E4) := Set.univ.pi fun j => tsupport (f j)
  have cK : IsCompact K := isCompact_univ_pi tf.1
  have mK : MeasurableSet K := cK.isClosed.measurableSet
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp cK
  let F : (Fin k → E4) → ℂ := fun y => ∏ j, f j (y j)
  have cF : Continuous F := continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)
  have F0 (y) (hy : y ∉ K) : F y = 0 := by
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport hj)
  let μ : Measure K := Measure.comap Subtype.val volume
  haveI : IsFiniteMeasure μ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe mK).comap_apply, Set.image_univ, Subtype.range_coe]; exact cK.measure_lt_top⟩
  have sub (g : (Fin k → E4) → ℂ) : ∫ y : K, g y * F y ∂μ = ∫ y, F y * g y := by
    rw [integral_subtype_comap mK fun y => g y * F y, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [F0 y hy, mul_zero]]
    simp only [mul_comm]
  have mem {s : ℂ} (hs : |s.im| < δ') (a : Fin 3 → ℝ) {y : Fin k → E4} (hy : y ∈ K) :
      (Fin.cons (pt τ s a) (euclid y) : Fin (k + 1) → Fin 4 → ℂ) ∈ tubeP (k + 1) := by
    have := abs_lt.mp hs
    exact pt_mem a (by linarith) (fun i j ij => tf.2 i j ij _ (hy i trivial) _ (hy j trivial)) fun j => by
      linarith [hm j _ (hy j trivial)]
  let G : ℂ → (Fin 3 → ℝ) → ℂ := fun s a => ∫ y, F y * B (Fin.cons (pt τ s a) (euclid y))
  have o : IsOpen {z : ℂ | |z.im| < δ'} := isOpen_lt (by fun_prop) continuous_const
  have dG (a) : DifferentiableOn ℂ (fun s => G s a) {z | |z.im| < δ'} := by
    intro s hs
    have := holo_int μ o (fun (y : K) s => B (Fin.cons (pt τ s a) (euclid y.1))) ?_ (fun y => ?_) (fun y => F y) (cF.comp continuous_subtype_val)
      (HasCompactSupport.of_compactSpace _) hs
    · have e : (fun s => G s a) = fun s => ∫ y : K, B (Fin.cons (pt τ s a) (euclid y.1)) * F y ∂μ :=
        funext fun s => (sub fun y => B (Fin.cons (pt τ s a) (euclid y))).symm
      rw [e]
      exact this.differentiableAt.differentiableWithinAt
    · refine cB.comp (f := fun p : K × ℂ => (Fin.cons (pt τ p.2 a) (euclid p.1.1) : Fin (k + 1) → Fin 4 → ℂ)) (Continuous.continuousOn ?_)
        fun p hp => mem hp.2 a p.1.2
      exact (pt_continuous k τ).comp (f := fun p : K × ℂ => (p.1.1, p.2, a)) (by fun_prop)
    · exact dB.comp (pt_differentiable τ a _).differentiableOn fun s hs => mem hs a y.2
  have real : (fun x : E4 => w (x 0) fun j => x j.succ) = fun x : E4 => G (x 0) fun j => x j.succ := by
    refine eq_of_tests ?_ ?_ fun h ch => ?_
    · refine cw.comp_continuous (f := fun x : E4 => ((x 0 : ℂ), fun j : Fin 3 => x j.succ)) (by fun_prop) fun x => by simpa using d0
    · have c : Continuous (Function.uncurry fun (x : E4) (y : K) => B (Fin.cons (pt τ (x 0) fun j => x j.succ) (euclid y.1)) * F y) := by
        refine Continuous.mul ?_ (cF.comp (continuous_subtype_val.comp continuous_snd))
        refine cB.comp_continuous (f := fun p : E4 × K => (Fin.cons (pt τ (p.1 0) fun j => p.1 j.succ) (euclid p.2.1) : Fin (k + 1) → Fin 4 → ℂ)) ?_
          fun p => mem (by simpa using d1) _ p.2.2
        exact (pt_continuous k τ).comp (f := fun p : E4 × K => (p.2.1, (p.1 0 : ℂ), fun j : Fin 3 => p.1 j.succ)) (by fun_prop)
      have := continuous_parametric_integral_of_continuous (μ := μ) c isCompact_univ
      simp only [Measure.restrict_univ] at this
      convert this using 2 with x
      exact (sub fun y => B (Fin.cons (pt τ (x 0) fun j => x j.succ) (euclid y))).symm
    · rw [hw h ch]
      simp only [up_eq]; rfl
  have all (a : Fin 3 → ℝ) {s : ℂ} (hs : |s.im| < δ') : w s a = G s a :=
    strip d1 ((dw a).mono fun z hz => lt_of_lt_of_le hz dd) (dG a) (fun t => by
      simpa using congrFun real ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons t a))) hs
  refine ⟨δ', d1, dd, fun h ch sh => ?_⟩
  let g : Fin (k + 1) → Test := Fin.cons h f
  have cg (j) : HasCompactSupport (g j) := Fin.cases (by simpa [g] using ch) (fun i => by simpa [g] using tf.1 i) j
  have pe (x : Fin (k + 1) → E4) : h (x 0) * ∏ j, f j (x j.succ) = ∏ j, g j (x j) := by simp [Fin.prod_univ_succ, g]
  have i : Integrable fun x : Fin (k + 1) → E4 => (h (x 0) * ∏ j, f j (x j.succ)) * B (euclid x) := by
    have s : Function.support (fun x : Fin (k + 1) → E4 => (h (x 0) * ∏ j, f j (x j.succ)) * B (euclid x)) ⊆
        Set.univ.pi fun j => tsupport (g j) := fun x hx j _ => subset_tsupport _ fun n =>
      hx (by simp only [pe]; rw [Finset.prod_eq_zero (Finset.mem_univ j) n, zero_mul])
    rw [← integrableOn_iff_integrable_of_support_subset s]
    refine ContinuousOn.integrableOn_compact (isCompact_univ_pi cg) (ContinuousOn.mul (Continuous.continuousOn ?_) (cB.comp
      euclid_continuous.continuousOn fun x hx => ?_))
    · simp only [pe]
      exact continuous_finset_prod _ fun j _ => (g j).continuous.comp (continuous_apply j)
    · have h0 : x 0 ∈ tsupport h := by simpa [g] using hx 0 trivial
      have hs : (fun j => x j.succ) ∈ K := fun j _ => by simpa [g] using hx j.succ trivial
      have e := euclid_cons (x 0) (fun j => x j.succ) τ
      rw [show (Fin.cons (x 0) fun j => x j.succ : Fin (k + 1) → E4) = x from Fin.cons_self_tail x] at e
      rw [e]
      exact mem (by simpa using sh _ h0) _ hs
  rw [Ins.integral_cons i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
  rw [integral_const_mul]
  by_cases hx : x ∈ tsupport h
  · congr 1
    rw [all _ (by simpa using sh x hx)]
    simp only [euclid_cons _ _ τ]; rfl
  · simp [image_eq_zero_of_nmem_tsupport hx]

example : NearContinue := nearContinue

end Recon
