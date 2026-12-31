import TargetReconstruction.FluxInputs.JumpBand
import TargetReconstruction.FluxInputs.JumpCut
import TargetReconstruction.FluxInputs.JumpEuclid
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {p : P k} {s τ ρ r d a e : ℝ} {y : Space} {l : ℝ → ℝ}
  {J : Fin 4 → V} {D : V →ₗ[ℂ] V} {b : X → ℝ}

def weight (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

def fluxSum (o : Ops V) (T : Theory V) (J : Fin 4 → V) (i : Fin k) (u : Fin k → V)
    (p : P k) (s : ℝ) (l : ℝ → ℝ) (b : X → ℝ) (z : ℂ) :=
  -∑ μ, weight μ * total o T (J μ) i u p s (temporal l μ) (spatial b μ) z

/-- Both temporal weights are supported on the plateau and its transitions. -/
theorem temporal_sub (l : ℝ → ℝ) (μ : Fin 4) : tsupport (temporal l μ) ⊆ tsupport l := by
  unfold temporal
  split
  · exact tsupport_deriv_subset
  · exact Subset.rfl

/-- For real parameters near zero the strip is valid uniformly over the plateau. -/
theorem near_room (B : Band i p s τ ρ d y) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t : ℝ, |t| ≤ d → Room i (curve p s t a) := by
  have c : Continuous fun w : ℝ × ℝ => curve p s w.2 w.1 :=
    (along_cont.comp (continuous_const.prodMk (continuous_ofReal.comp continuous_fst))).prodMk
      (by fun_prop)
  obtain ⟨U,L,ho,_,hu,hl,h⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
    (isCompact_Icc (a := -d) (b := d)) ((room_open i).preimage c)
    (by
      rintro ⟨a,t⟩ ⟨(rfl : a = 0),ht⟩
      exact B.room t (abs_le.mpr ht) _ (by simpa using arc_zero))
  exact eventually_of_mem (ho.mem_nhds (hu rfl)) fun a ha t ht =>
    @h (a,t) ⟨ha,hl (abs_le.mp ht)⟩

/-- On the real line the current integral in each direction equals the Euclidean one. -/
theorem total_real (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d)
    (hr : ∀ t : ℝ, |t| ≤ d → Room i (curve p s t a)) (μ : Fin 4) :
    total o T (J μ) i u p s (temporal l μ) (spatial b μ) a =
      ∫ x, (fderiv ℝ (test b l (a*s)) x (EuclideanSpace.single μ 1) : ℂ) *
        G (k+1) (Fin.cons x (base p + a • drift p)) (Fin.cons (J μ) (pre o i.castSucc u)) := by
  rw [split_integral _ (a*s)]
  apply integral_congr_ae
  have nae : ∀ᵐ t : ℝ, t ≠ -(a*(s-y 3)) := by
    rw [ae_iff]; simp
  have ae' : ∀ᵐ w : ℝ × X, w.1 ≠ -(a*(s-y 3)) :=
    Measure.quasiMeasurePreserving_fst.ae nae
  filter_upwards [ae'] with w hw
  rcases w with ⟨t,ξ⟩
  simp only [test_deriv H.smooth L.smooth,ofReal_mul]
  by_cases ht : t ∈ tsupport (temporal l μ)
  · have hd := (abs_le.mpr (L.small (temporal_sub _ _ ht))).trans he
    have g : gap i (curve p s t a) ≠ 0 := by
      rw [curve_gap B.hi, ofReal_re]
      exact fun h => hw (eq_neg_of_add_eq_zero_left h)
    rw [euclid_val H.E H.C (H.odd μ) B.hi u ξ (hr t hd) g]
  · simp [image_eq_zero_of_notMem_tsupport ht]

/-- The plateau identity holds near the start of the segment by the bump hypothesis. -/
theorem flux_real (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (L : Window e l) (he : 2*e ≤ d) (ep : 0 < e) :
    ∀ᶠ a : ℝ in 𝓝 0, fluxSum o T J i u p s l b a =
      T.continued (update u i (D (u i))) (along p a) := by
  have hy : ‖y‖ < r := by linarith [B.hy,H.sep,B.hs,abs_nonneg s,norm_nonneg y]
  have c : Continuous (fun a : ℝ => |a*y 3 - a*s|) := by fun_prop
  filter_upwards [near_room B,(isOpen_lt c continuous_const).eventually_mem
    (show |(0:ℝ)*y 3 - 0*s| < e by simpa)] with a hr ha
  let x := base p + a • drift p
  have hx : euclidean x ∈ tube k := by
    rw [show euclidean x = along p a from (along_real p a).symm]
    exact (hr 0 (by rw [abs_zero]; linarith)).1
  have ho := ordered_of_tube hx
  have inj : Injective x := fun _ _ eq => ho.injective (congrArg (fun z : Space => z 3) eq)
  have spx : sp (x i) = sp y := by
    funext j
    simp [x,sp,base,drift,B.hi,show j.castSucc ≠ 3 from Fin.castSucc_ne_last j]
  have tx : x i 3 = a*y 3 := by simp [x,base,drift,B.hi]
  have one : ∀ᶠ z in 𝓝 (x i), test b l (a*s) z = 1 := by
    have ca : Continuous (fun z : Space => ∑ j, sp z j ^ 2) := by unfold sp; fun_prop
    have ct : Continuous (fun z : Space => |z 3 - a*s|) := by fun_prop
    have le : ∑ j, sp (x i) j ^ 2 < r^2 := by
      rw [spx]
      nlinarith [norm_sp y,norm_nonneg y,sq_nonneg (y 3)]
    have lt : |x i 3 - a*s| < e := by rw [tx]; exact ha
    filter_upwards [(isOpen_lt ca continuous_const).eventually_mem le,
      (isOpen_lt ct continuous_const).eventually_mem lt] with z hz ht
    rw [test,L.unit _ ht,H.unit _ (le_of_lt hz),one_mul]
  have zero (n : Fin k) (hn : n ≠ i) : ∀ᶠ z in 𝓝 (x n), test b l (a*s) z = 0 := by
    have h : x n 3 - a*s ∉ tsupport l := by
      intro h
      have d' := (abs_le.mpr (L.small h)).trans he
      exact other_times (hr _ d') n hn (by unfold x; ring)
    have c' : Continuous fun z : Space => z 3 - a*s := by fun_prop
    filter_upwards [(c'.tendsto (x n)).eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
      with z hz
    rw [test,show l (z 3 - a*s) = 0 from hz,zero_mul]
  have e' := H.bump k (pre o i.castSucc u) x inj i (test b l (a*s))
    (test_smooth H.smooth L.smooth _) (test_compact H.compact L.compact _) one zero
  rw [hit_pre] at e'
  rw [along_real, H.C _ _ _ (fun _ _ h => ho h)]
  simp only [fluxSum, total_real H B u L he hr, weight]
  exact e'

end TargetReconstruction.Flux.Jump
end
