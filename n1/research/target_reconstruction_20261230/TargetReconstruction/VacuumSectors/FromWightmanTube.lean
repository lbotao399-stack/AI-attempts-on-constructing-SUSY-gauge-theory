import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.VacuumSectors.FromWightmanData
import TargetReconstruction.VacuumSectors.FromWightmanShift
import TargetReconstruction.Reconstruction.FullBoundary

namespace TargetReconstruction.Donor.Back
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {k : ℕ}

/-- Spatial imaginary parts as a Euclidean vector. -/
private def spaceIm (z : Fin 4 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun μ => (z μ.succ).im

/-- Neighbouring timelike differences give a timelike difference for every ordered pair. -/
private theorem pair_lt {z : Fin k → Fin 4 → ℂ} (hz : z ∈ LatticeGap.tube k)
    (i j : Fin k) (h : i < j) : ‖spaceIm (z j) - spaceIm (z i)‖ < (z j 0).im - (z i 0).im := by
  have step (p q : Fin k) (hp : p.val + 1 = q.val) :
      ‖spaceIm (z q) - spaceIm (z p)‖ < (z q 0).im - (z p 0).im := by
    obtain ⟨a, b⟩ := hz p q hp
    simp only [sub_im] at a b
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' a]
    simpa only [spaceIm, PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using b
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero => exact (Nat.not_lt_zero i.val h).elim
    | succ j ih =>
      have hj := step j.castSucc j.succ rfl
      rcases (show i ≤ j.castSucc from Nat.le_of_lt_succ (show i.val < j.val + 1 from h)).eq_or_lt with e | l
      · rwa [e]
      · refine (norm_sub_le_norm_sub_add_norm_sub _ (spaceIm (z j.castSucc)) _).trans_lt ?_
        linarith [ih l]

/-- The inverse permutation takes the donor tube into the target tube. -/
private theorem tube_back {z : Fin k → Fin 4 → ℂ} (hz : z ∈ LatticeGap.tube k) :
    (fun j => backC (z j)) ∈ Paper.tube k := by
  intro i j h
  have e := pair_lt hz i j h
  have a := (norm_nonneg _).trans_lt e
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' a] at e
  simp [spaceIm, Fin.sum_univ_three] at e
  simp [lorentzForm, metric, Fin.sum_univ_four, backC]
  constructor
  · linarith
  · linarith

/-- Changing coordinates back is holomorphic. -/
private theorem back_diff : Differentiable ℂ (fun (z : Fin k → Fin 4 → ℂ) j => backC (z j)) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  fin_cases μ <;> simp [backC] <;> fun_prop

/-- Boundary points in the target are given by the shifted path. -/
private theorem shifted_eq (x : Fin k → Space) (ε : ℝ) :
    (fun j => toOldC (shifted ε x j)) = path (fun j => toOld (x j)) (ε * I) := by
  funext j μ
  fin_cases μ <;> simp [shifted, path]
  ring

/-- The product of coordinate permutations preserves volume. -/
private theorem change_integral (g : (Fin k → E4) → ℂ) :
    (∫ x : Fin k → Space, g (fun j => toOld (x j))) = ∫ y, g y := by
  let e : (Fin k → Space) ≃ᵐ (Fin k → E4) :=
    MeasurableEquiv.piCongrRight (fun _ => toOld.toHomeomorph.toMeasurableEquiv)
  have mp : MeasurePreserving e := volume_preserving_pi (α' := fun _ : Fin k => Space)
    (β' := fun _ => E4) (f := fun _ => toOld) fun _ => toOld.measurePreserving
  exact mp.integral_comp e.measurableEmbedding g

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : TargetReconstruction.Ops V}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PoincareRep H} {Ω : U.smooth}
  {φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth}
  {W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ}

/-- The target word on inverse images is the corresponding donor product. -/
private theorem word_eq (U : PoincareRep H) (Ω : U.smooth)
    (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
    (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ)
    (v : Fin k → V) (g : Fin k → GoT.Test) :
    (new U Ω φ W).word (List.ofFn fun j => (v j, unpull (g j))) Ω =
      (List.ofFn fun j => φ (v j) (g j)).prod Ω := by
  simpa only [List.map_ofFn, Function.comp_def] using
    word_unpull U Ω φ W (List.ofFn fun j => (v j, g j))

/-- The target boundary condition in donor coordinates uses the shifted path. -/
private theorem boundary (h : Wightman o (new U Ω φ W)) (v : Fin k → V) (g : Fin k → GoT.Test) :
    Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, W k v (path x (ε * I)) * ∏ j, g j (x j))
      (𝓝[>] 0) (𝓝 ⟪(Ω : H), ((List.ofFn fun j => φ (v j) (g j)).prod Ω : H)⟫_ℂ) := by
  rw [← word_eq U Ω φ W]
  refine (h.boundary v (fun j => unpull (g j))).2.congr fun ε => ?_
  rw [← change_integral (fun x => W k v (path x (ε * I)) * ∏ j, g j (x j))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∏ j, g j (toOld (x j))) * W k v (fun j => toOldC (shifted ε x j)) = _
  rw [shifted_eq, mul_comm]


/-- The canonical continuation has the same values on the two boundary paths. -/
private theorem value_eq {T : GoT.Theory} (f : Fields T) (sp : T.U.SpectrumIn GoT.forwardCone)
    {v : Fin k → T.L} {G} (hg : LatticeGap.Continues T v G)
    (x : Fin k → E4) {ε : ℝ} (he : 0 < ε) : G (path x (ε * I)) = G (Recon.bd x ε) := by
  have e : pt x (ε * I) = Recon.bd x ε := by
    funext j μ
    by_cases h : μ = 0
    · simp [pt, Recon.bd, h]; ring
    · simp [pt, Recon.bd, h]
  rw [path_eq, e]
  exact tubeShift T f sp k v G hg _ (Recon.bd_mem x he) _

/-- Compact support gives integrability along the target boundary path. -/
private theorem path_int {F : (Fin k → Fin 4 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ F (LatticeGap.tube k)) {g : Fin k → GoT.Test}
    (hg : ∀ j, HasCompactSupport (g j)) {ε : ℝ} (he : 0 < ε) :
    Integrable fun x : Fin k → E4 => F (path x (ε * I)) * ∏ j, g j (x j) := by
  refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ ?_) (HasCompactSupport.mul_left ?_)
  · refine hf.continuousOn.comp_continuous ?_ (fun x => path_mem x (by simpa [upper] using he))
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    simp only [path]
    fun_prop
  · exact continuous_finsetProd _ fun j _ => (g j).continuous.comp (continuous_apply j)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (hg j).isCompact)
      fun x hx j _ => subset_tsupport _ fun h' => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j) h'

/-- Comparing both boundary values with the canonical continuation identifies the donor function. -/
theorem continues (h : Wightman o (new U Ω φ W)) (f : Fields (plain o U Ω φ))
    (sp : U.SpectrumIn GoT.forwardCone) (k : ℕ) (v : Fin k → V) :
    LatticeGap.Continues (plain o U Ω φ) v (W k v) := by
  have d : DifferentiableOn ℂ (W k v) (LatticeGap.tube k) := by
    have a := (h.analytic v).comp back_diff.differentiableOn (fun _ hz => tube_back hz)
    simpa only [Function.comp_def, new, toOld_back] using a
  obtain ⟨G, dG, bG⟩ := Recon.exists_fullBoundary (.of_fields f sp) k v
  have hg : LatticeGap.Continues (plain o U Ω φ) v G := ⟨dG, fun g _ => (bG g).2⟩
  have eq : Set.EqOn (W k v) G (LatticeGap.tube k) := by
    intro z hz
    refine sub_eq_zero.mp (path_unique (D := fun z => W k v z - G z)
      (d.sub dG) (fun g hc => ?_) hz)
    have lim := (boundary h v g).sub (bG g).2
    change Tendsto _ _ (𝓝 (_ - ⟪(Ω : H), ((List.ofFn fun j => φ (v j) (g j)).prod Ω : H)⟫_ℂ)) at lim
    rw [sub_self] at lim
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [← integral_sub (path_int d hc he) ((bG g).1 ε he)]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only
      rw [value_eq f sp hg x he, sub_mul])
  refine ⟨d, fun g _ => (bG g).2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact integral_congr_ae (.of_forall fun x => congrArg (fun c => c * ∏ j, g j (x j))
    (eq (Recon.bd_mem x he)).symm)

end
end TargetReconstruction.Donor.Back
