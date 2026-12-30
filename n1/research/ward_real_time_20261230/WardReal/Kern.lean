import WardReal.Conf
import WardReal.Point
import WardReal.Slices
import RealFlux.Leaf

/-! # The Euclidean kernel with a current

`kern` is the correlation function with the current at one point and the other fields at fixed points. It is a current without divergence away from these
points, and its flux through a product of cutoff functions is the variation of the field inside. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi
open Recon.Density (ins ins_contDiff ins_injective)
open RealFlux (X3 Pt e4 e4L e4_smooth e4_continuous e4_dir e4_smul e4_add dir et ek flux e4_preserving test_deriv)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {T : Theory} {K : Ker T.L} {J : Fin 4 → T.L} {n : ℕ} {i : Fin (n + 1)} {v : Fin n → T.L} {y : Fin n → E4}

/-- The kernel with the current at `p`. -/
def kern (K : Ker T.L) (J : Fin 4 → T.L) (i : Fin (n + 1)) (v : Fin n → T.L) (y : Fin n → E4) (μ : Fin 4) (p : Pt) : ℂ :=
  K (n + 1) (ins i (e4 p) y) (i.insertNth (α := fun _ => T.L) (J μ) v)

theorem kern_smooth (cl : Clauses T K) (hy : Injective y) (μ : Fin 4) : ContDiffOn ℝ ∞ (kern K J i v y μ) {p | ∀ a, e4 p ≠ y a} := by
  have a : ContDiff ℝ ∞ fun p : Pt => ins i (e4 p) y := (ins_contDiff i).comp (e4_smooth.prodMk contDiff_const)
  exact (cl.smooth (n + 1) (i.insertNth (α := fun _ => T.L) (J μ) v)).comp a.contDiffOn fun p hp => ins_injective i hy hp

theorem kern_open (y : Fin n → E4) : IsOpen {p : Pt | ∀ a, e4 p ≠ y a} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_ne.preimage e4_continuous

/-- The derivative of the kernel is the kernel of the derivative. -/
theorem kern_deriv (cl : Clauses T K) (hy : Injective y) {p : Pt} (hp : ∀ a, e4 p ≠ y a) (μ ν : Fin 4) :
    fderiv ℝ (kern K J i v y μ) p (dir ν) = K (n + 1) (ins i (e4 p) y) (i.insertNth (α := fun _ => T.L) (T.der ν (J μ)) v) := by
  have d : DifferentiableAt ℝ (kern K J i v y μ) p := ((kern_smooth cl hy μ).contDiffAt ((kern_open y).mem_nhds hp)).differentiableAt (by simp)
  have a := d.hasFDerivAt.hasLineDerivAt (dir ν)
  have b := cl.der (n + 1) i (i.insertNth (α := fun _ => T.L) (J μ) v) (ins i (e4 p) y) ν (ins_injective i hy hp)
  have e1 : ∀ t : ℝ, update (ins i (e4 p) y) i (ins i (e4 p) y i + t • EuclideanSpace.single ν (1 : ℝ)) = ins i (e4 (p + t • dir ν)) y := fun t => by
    rw [e4_add, e4_smul, e4_dir, ins, Fin.insertNth_apply_same, Fin.update_insertNth]
  simp only [e1] at b
  simp only [Fin.insertNth_apply_same, Fin.update_insertNth] at b
  exact HasDerivAt.unique a b

theorem kern_sum (V : Fin 4 → T.L) (x : Fin (n + 1) → E4) :
    ∑ μ, K (n + 1) x (i.insertNth (α := fun _ => T.L) (V μ) v) = K (n + 1) x (i.insertNth (α := fun _ => T.L) (∑ μ, V μ) v) := by
  have e : ∀ U, K (n + 1) x (i.insertNth (α := fun _ => T.L) U v) = (K (n + 1) x).toLinearMap (i.insertNth (α := fun _ => T.L) 0 v) i U := fun U => by
    rw [MultilinearMap.toLinearMap_apply, Fin.update_insertNth]
  simp only [e, map_sum]

/-- The kernel is conserved away from the points `y`. -/
theorem kern_current (cl : Clauses T K) (dJ : ∑ μ, T.der μ (J μ) = 0) (hy : Injective y) {R : ℝ} {Y : Pt}
    (off : ∀ p : Pt, |p.1| < R → p ≠ Y → ∀ a, e4 p ≠ y a) : CurrentOff R Y (kern K J i v y) where
  smooth μ := (kern_smooth cl hy μ).mono fun p hp => off p hp.1 hp.2
  div p h1 h2 := by
    have h : ∑ μ, fderiv ℝ (kern K J i v y μ) p (dir μ) = 0 := by
      simp only [kern_deriv cl hy (off p h1 h2), kern_sum (K := K) (i := i) (v := v) (fun μ => T.der μ (J μ)), dJ]
      exact (K (n + 1) _).map_coord_zero i (by simp)
    rw [Fin.sum_univ_succ] at h
    exact h

/-- The flux of the kernel through a cutoff function in coordinates. -/
theorem kern_flux (F : Test) (p : Pt) : flux (kern K J i v y) (fun p => F (e4 p)) p = fluxAt K J i v F y (e4 p) := by
  have d (ν : Fin 4) : fderiv ℝ (fun p => F (e4 p)) p (dir ν) = partialT ν F (e4 p) := by simpa using test_deriv F p 0 ν
  rw [flux, fluxAt]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)).trans (Fin.sum_univ_succ _).symm
  · rw [← d 0]; rfl
  · rw [← d k.succ]; rfl

variable {om : Word T.L → ℂ} {δ : Module.End ℂ T.L}

/-- **The jump of the charge is the variation.** -/
theorem kern_jump (cl : Clauses T K) (r : Rep K om) (oJ : ∀ μ, T.par (J μ) = -J μ) (dJ : ∑ μ, T.der μ (J μ) = 0) (w : Ward T om J δ) (j : Fin n)
    (ij : j.val = i.val) (hv : Homg T (v j)) (hy : Injective y) {R : ℝ} {Y : Pt} (yj : y j = e4 Y) (hY : |Y.1| < R)
    (away : ∀ a, a ≠ j → ∀ p : Pt, |p.1| < R → e4 p ≠ y a) {χ : X3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ)
    (χ1 : ∀ᶠ x in 𝓝 Y.2, χ x = 1) :
    Tendsto (fun ε : ℝ => charge (kern K J i v y) χ (Y.1 - ε) - charge (kern K J i v y) χ (Y.1 + ε)) (𝓝[>] 0) (𝓝 (K n y (update v j (δ (v j))))) := by
  have cur : CurrentOff R Y (kern K J i v y) := kern_current cl dJ hy fun p h1 h2 a => by
    by_cases e : a = j
    · rw [e, yj]; exact fun q => h2 (e4L.injective q)
    · exact away a e p h1
  -- a cutoff function in time
  have op : IsOpen {s : ℝ | |s| < R} := isOpen_lt continuous_abs continuous_const
  obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 op Y.1 hY
  let β : ContDiffBump Y.1 := ⟨d / 4, d / 2, by positivity, by linarith⟩
  let θ : ℝ → ℂ := fun s => (β s : ℂ)
  have hθ : ContDiff ℝ ∞ θ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have cθ : HasCompactSupport θ := β.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have sθ : tsupport θ ⊆ {s | |s| < R} := by
    refine (closure_mono (show support θ ⊆ support β from fun s hs e => hs (by simp [θ, e]))).trans ?_
    rw [← tsupport, β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show d / 2 < d by linarith)).trans hd
  have θ1 : ∀ᶠ s in 𝓝 Y.1, θ s = 1 := by
    filter_upwards [β.eventuallyEq_one] with s hs
    simp only [θ, hs]; simp
  obtain ⟨-, -, lim⟩ := flux_jump cur hχ cχ χ1 hθ cθ sθ θ1
  -- the cutoff function as a test function
  let g : E4 → ℂ := fun X => θ (e4L.symm X).1 * χ (e4L.symm X).2
  have hg : ContDiff ℝ ∞ g := ((hθ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).comp e4L.symm.contDiff
  have hc : HasCompactSupport (fun p : Pt => θ p.1 * χ p.2) := HasCompactSupport.intro (cθ.isCompact.prod cχ.isCompact) fun p hp => by
    by_cases h1 : p.1 ∈ tsupport θ
    · have h2 : p.2 ∉ tsupport χ := fun h2 => hp ⟨h1, h2⟩
      simp [image_eq_zero_of_nmem_tsupport h2]
    · simp [image_eq_zero_of_nmem_tsupport h1]
  have cg : HasCompactSupport g := hc.comp_homeomorph e4L.symm.toHomeomorph
  let F : Test := cg.toSchwartzMap hg
  have Fe (p : Pt) : F (e4 p) = θ p.1 * χ p.2 := by
    show θ (e4L.symm (e4L p)).1 * χ (e4L.symm (e4L p)).2 = _
    rw [e4L.symm_apply_apply]
  have near : ∀ᶠ X in 𝓝 (e4 Y), F X = 1 := by
    have h : ∀ᶠ p in 𝓝 Y, θ p.1 * χ p.2 = 1 := by
      filter_upwards [(continuous_fst.tendsto Y).eventually θ1, (continuous_snd.tendsto Y).eventually χ1] with p h1 h2
      rw [h1, h2, one_mul]
    have c : Tendsto e4L.symm (𝓝 (e4 Y)) (𝓝 Y) := by
      have := e4L.symm.continuous.tendsto (e4L Y); rwa [e4L.symm_apply_apply] at this
    filter_upwards [c.eventually h] with X hX using hX
  obtain ⟨O, hO1, hO, YO⟩ := eventually_nhds_iff.1 near
  have far : ∀ a, a ≠ j → y a ∉ tsupport F := fun a ha hm => by
    have sub : tsupport F ⊆ e4L.symm ⁻¹' (tsupport θ ×ˢ (univ : Set X3)) := by
      refine closure_minimal (fun X hX => ⟨?_, trivial⟩) (((isClosed_tsupport θ).prod isClosed_univ).preimage e4L.symm.continuous)
      exact subset_tsupport _ fun e => hX (show θ (e4L.symm X).1 * χ (e4L.symm X).2 = 0 by rw [e, zero_mul])
    refine away a ha (e4L.symm (y a)) (sθ (sub hm).1) ?_
    exact e4L.apply_symm_apply _
  have wp := ward_point cl r oJ w i j ij v hv hy (F := F) cg hO (by rw [yj]; exact YO) hO1 far
  have ch := e4_preserving.integral_comp e4L.toHomeomorph.measurableEmbedding fun X => fluxAt K J i v F y X
  rw [← wp, ← ch]
  simpa only [← Fe, kern_flux] using lim

end WardReal
