import GoldQuotient

/-! # A measurable retained gauge test representing the physical strength pair -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem gauge_version {N : Side} {F : Orbit N → ℂ}
    (hm : AEMeasurable F (city N))
    (he : ∀ u v : Orbit N, u.1 = v.1 → F u = F v) :
    ∃ f : GaugeField (N*2) → ℂ, Measurable f ∧ ∀ᵐ u ∂city N, f (readLinks u) = F u := by
  let a := fun X : Pane N => ∫ τ, hm.mk F (X,τ) ∂depot N
  have ha : Measurable a :=
    (hm.measurable_mk.stronglyMeasurable.integral_prod_right' (ν:=depot N)).measurable
  have hp : Continuous (portLink : SU2 → SU.E) :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have hP : Measurable (portLinks (N:=N*2)) :=
    (continuous_pi fun i => hp.comp (continuous_apply i)).measurable
  refine ⟨a ∘ portLinks,ha.comp hP,?_⟩
  have hh : ∀ᵐ X ∂prior SU.group (More N), ∀ᵐ τ ∂depot N, F (X,τ) = hm.mk F (X,τ) :=
    Measure.ae_ae_of_ae_prod hm.ae_eq_mk
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=depot N)).ae hh] with u hu
  change (∫ τ, hm.mk F (u.1,τ) ∂depot N) = F u
  rw [integral_congr_ae (show (fun τ => hm.mk F (u.1,τ)) =ᵐ[depot N] (fun _ => F u) from
    hu.mono fun τ hτ => hτ.symm.trans (he _ _ rfl))]
  simp

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i : ℕ)

private theorem goldPush_pane (d lag : ℕ) (f : Orbit (cell m B R.L (i+d)) → ℂ)
    (hf : ∀ u v : Orbit (cell m B R.L (i+d)), u.1 = v.1 → f u = f v)
    (s t : Orbit (cell m B R.L i)) (he : s.1 = t.1) :
    goldPush G m B β i d lag f s = goldPush G m B β i d lag f t := by
  induction d generalizing lag with
  | zero => exact hf _ _ he
  | succ d ih =>
    rw [goldPush]
    apply ih
    intro u v huv
    simp only [pushContraction,huv]

variable (d : ℕ) {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+d)) b w)
include h

theorem retainedBeam_gauge
    (x y : Site (cell m B R.L (i+d))) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4)
    (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i d b w (fun _ => 1)) :
    let O := fun U => latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ)
    let A := fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
      latticeField y U (.bilinear (decide (γ.val < 2)))
    let v := ∫ s, z s ∂city _
    v ≠ 0 ∧ ∃ f : GaugeField (cell m B R.L i*2) → ℂ, Measurable f ∧
      (∀ᵐ s ∂city _, z s * f (readLinks s) = retainedBeam G m B β i d b w O s) ∧
      Integrable (fun s => z s * f (readLinks s)) (city _) ∧
      (∫ s, z s * f (readLinks s) ∂city _) / v = expectation b w O ∧
      Integrable (fun s => ‖z s‖ * ‖f (readLinks s)‖^2) (city _) ∧
      4 * (∫ s, ‖z s‖ * ‖f (readLinks s)‖^2 ∂city _) / ‖v‖ ≤ ‖expectation b w A‖ := by
  intro O A v
  let F := retainedBeam G m B β i d b w O
  let Z := retainedBeam G m B β i d b w (fun _ => 1)
  have ho : Tame O := (Reflection.latticeField_tame _ _).mul (Reflection.latticeField_tame _ _)
  have hF : Integrable F (city _) := (retainedBeam_total G m B β i d h ho).1
  have hZ : Integrable Z (city _) := (retainedBeam_total G m B β i d h (tame_const 1)).1
  have hp (P : GaugeField (cell m B R.L (i+d)*2) → Grassmann (cell m B R.L (i+d)))
      (s t : Orbit (cell m B R.L i)) (he : s.1 = t.1) :
      retainedBeam G m B β i d b w P s = retainedBeam G m B β i d b w P t :=
    goldPush_pane G m B β i d 0 _ (fun u v huv => by
      apply congrArg (seaDensity b w P)
      funext e
      simp only [readLinks,huv]) s t he
  obtain ⟨f,hf,hf'⟩ := gauge_version
    (hF.aestronglyMeasurable.aemeasurable.div hZ.aestronglyMeasurable.aemeasurable)
    (fun s t he => congrArg₂ (· / ·) (hp O s t he) (hp (fun _ => 1) s t he))
  obtain ⟨hn,hi,he,hi',hc⟩ := retainedBeam_quotient G m B β i d h x y hd ρ σ α τ υ γ z hz
  have hg : ∀ᵐ s ∂city _, f (readLinks s) = F s / z s := by
    filter_upwards [hf',hz] with s hs hsz
    rw [hsz]
    exact hs
  have hy : (fun s => z s * f (readLinks s)) =ᵐ[city _] (fun s => z s * (F s / z s)) :=
    hg.mono fun s hs => congrArg (z s * ·) hs
  have hu : (fun s => ‖z s‖ * ‖f (readLinks s)‖^2) =ᵐ[city _]
      (fun s => ‖z s‖ * ‖F s / z s‖^2) :=
    hg.mono fun s hs => congrArg (fun a : ℂ => ‖z s‖ * ‖a‖^2) hs
  refine ⟨hn,f,hf,?_,hi.congr hy.symm,?_,hi'.congr hu.symm,?_⟩
  · filter_upwards [hg,hz] with s hs hsz
    rw [hs,hsz]
    exact (retainedBeam_chiral G m B β i d h x y hd ρ σ α τ υ γ s).cancel
  · rw [integral_congr_ae hy]
    exact he
  · rw [integral_congr_ae hu]
    exact hc
end
end Paper.Occupied
