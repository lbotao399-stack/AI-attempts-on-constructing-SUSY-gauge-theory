import GoldPush

/-! # Both microscopic laws, with their own exact denominators, on every retained mesh -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff Reflection
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : Side}

/-- Properties used before transporting a marked density. -/
structure ChiralEntry (N : Side) (b : ℝ) (w : SU2 → ℝ) : Prop where
  nonneg : ∀ U : GaugeField (N*2), 0 ≤ wilsonWeight b w U
  admissible : ∀ U : GaugeField (N*2), wilsonWeight b w U ≠ 0 →
    Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*j
  finite : ∀ {O : GaugeField (N*2) → Grassmann N}, Tame O →
    Integrable (seaDensity b w O) (gaugeMeasure (N*2)) ∧
      (∫ U, seaDensity (N:=N) b w (fun _ => 1) U ∂gaugeMeasure (N*2)) ≠ 0

/-- No lower bound on the initial block B, no lower bound on the
period factor m and no matching condition on either fitted beta. -/
theorem mesh_entries (L : Side) (hL : 1 < L.val) :
    ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (m B : Side),
      (∀ (u b : ℝ), 0 ≤ u → ∀ clip : RG.Clip,
        ChiralEntry (cell m B L k) 0 (actionCutoff
          (Pressure.temp (u+k*(SU.group.slopeConstant * Real.log L.val))) b (flowAction clip))) ∧
      (∀ (b : ℝ) {w : SU2 → ℝ}, IsCutoff w → (∀ g, w g ≠ 0 → size g ≤ ε) →
        ChiralEntry (cell m B L k) b w) := by
  obtain ⟨ε,he,he',h⟩ := mesh_index_radius L hL
  refine ⟨ε,he,?_⟩
  filter_upwards [h,mesh_threshold_small L hL he] with k hk ht m B
  constructor
  · intro u b hu clip
    obtain ⟨ht₁,ht₂⟩ := ht u hu
    refine ⟨sharp_weight_nonneg _ _ _ _, fun U hU => hk m B (opposite _) U ?_,
      fun ho => sea_sharp clip b ht₁ (ht₂.trans he') ho⟩
    have hm : U ∈ collar _ (Pressure.temp (u+k*(SU.group.slopeConstant * Real.log L.val))) := by
      by_contra hn
      exact hU (by rw [bare_weight,if_neg (mt (faceMask_iff U _).mp hn)])
    exact fun p hp => (hm p hp).trans ht₂
  · intro b w hw hs
    refine ⟨(wilsonFamily _ b hw).nonneg,fun U hU => hk m B (opposite _) U ?_,
      fun ho => sea_smooth b hw ho⟩
    intro p hp
    have hn := (Finset.prod_ne_zero_iff.mp hU) p (Finset.mem_univ _)
    rw [if_pos hp] at hn
    exact hs _ (right_ne_zero_of_mul hn)

def sourceBeam (b : ℝ) (w : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N)
    (u : Orbit N) : ℂ := seaDensity b w O (readLinks u)

variable {b : ℝ} {w : SU2 → ℝ}

theorem sourceBeam_read (h : ChiralEntry N b w) {O : GaugeField (N*2) → Grassmann N}
    (ho : Tame O) :
    Integrable (sourceBeam b w O) (city N) ∧
      (∫ u, sourceBeam b w O u ∂city N) =
        ∫ U, seaDensity b w O U ∂gaugeMeasure (N*2) := by
  have hi := (h.finite ho).1
  have hm := read_links_preserve N
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (seaDensity b w O) _ from
      by rw [hm.map_eq]; exact hi.aestronglyMeasurable)).symm

theorem sourceBeam_chiral (h : ChiralEntry N b w)
    (x y : Site N) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4) (u : Orbit N) :
    ChiralBound (sourceBeam b w (fun _ => 1) u)
      (sourceBeam b w (fun U => latticeField x U (.strength ρ σ α) *
        latticeField y U (.strength τ υ γ)) u)
      (sourceBeam b w (fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
        latticeField y U (.bilinear (decide (γ.val < 2)))) u) := by
  by_cases hz : wilsonWeight b w (readLinks u) = 0
  · simp [sourceBeam,seaDensity,ChiralBound,hz]
  obtain ⟨hu,j,hj⟩ := h.admissible (readLinks u) hz
  exact (strength_chiral_bound _ _ hu hj x y hd ρ σ α τ υ γ).smul (h.nonneg _)

section Retained
variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

def retainedBeam (b : ℝ) (w : SU2 → ℝ)
    (O : GaugeField (cell m B R.L (i+d)*2) → Grassmann (cell m B R.L (i+d))) :=
  goldPush G m B β i d 0 (sourceBeam b w O)

variable (h : ChiralEntry (cell m B R.L (i+d)) b w)
include h

theorem retainedBeam_total {O : GaugeField (cell m B R.L (i+d)*2) → Grassmann (cell m B R.L (i+d))}
    (ho : Tame O) :
    Integrable (retainedBeam G m B β i d b w O) (city _) ∧
    (∫ s, retainedBeam G m B β i d b w O s ∂city _) =
      latticeIntegral b w O / massIntegral (cell m B R.L (i+d)) := by
  obtain ⟨hi,he⟩ := sourceBeam_read h ho
  obtain ⟨hf,ht⟩ := goldPush_balance G m B β i d 0 hi
  exact ⟨hf,ht.trans (he.trans (sea_integral (fun U hu => (h.admissible U hu).1) O))⟩

theorem retainedBeam_expectation
    {O : GaugeField (cell m B R.L (i+d)*2) → Grassmann (cell m B R.L (i+d))} (ho : Tame O) :
    let v := ∫ s, retainedBeam G m B β i d b w (fun _ => 1) s ∂city _
    v ≠ 0 ∧ (∫ s, retainedBeam G m B β i d b w O s ∂city _) / v = expectation b w O := by
  dsimp only
  rw [(retainedBeam_total G m B β i d h ho).2,
    (retainedBeam_total G m B β i d h (tame_const 1)).2,div_div_div_cancel_right₀ mass_ne]
  refine ⟨?_,rfl⟩
  rw [← sea_integral (fun U hu => (h.admissible U hu).1)]
  exact (h.finite ho).2

theorem retainedBeam_chiral (x y : Site (cell m B R.L (i+d))) (hd : x ≠ y)
    (ρ σ α τ υ γ : Fin 4) (s : Orbit (cell m B R.L i)) :
    ChiralBound (retainedBeam G m B β i d b w (fun _ => 1) s)
      (retainedBeam G m B β i d b w (fun U => latticeField x U (.strength ρ σ α) *
        latticeField y U (.strength τ υ γ)) s)
      (retainedBeam G m B β i d b w (fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
        latticeField y U (.bilinear (decide (γ.val < 2)))) s) := by
  exact goldPush_chiral G m B β i d 0 (sourceBeam_read h (tame_const 1)).1
    (sourceBeam_read h ((latticeField_tame _ _).mul (latticeField_tame _ _))).1
    (sourceBeam_read h ((latticeField_tame _ _).mul (latticeField_tame _ _))).1
    (sourceBeam_chiral h x y hd ρ σ α τ υ γ) s
end Retained
end
end Paper.Occupied
