import GoldContinuous

/-! # Continuous physical test on a retained gauge window

The norm budget depends on the retained mesh, the last coupling and a
physical two-bilinear expectation. There is no product over intervening scales.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

theorem retainedBeam_test {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w) {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
    (x y : Site (cell m B R.L (i+(d+1)))) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4)
    (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i (d+1) b w (fun _ => 1)) :
    let O := fun U => latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ)
    let A := fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
      latticeField y U (.bilinear (decide (γ.val < 2)))
    let v := ∫ s, z s ∂city _
    let r := Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))
    v ≠ 0 ∧ ∃ g : C(GaugeField (cell m B R.L i * 2), ℂ),
      (∀ᵐ s ∂city _, z s * g (readLinks s) = retainedBeam G m B β i (d+1) b w O s) ∧
      Integrable (fun s => z s * g (readLinks s)) (city _) ∧
      (∫ s, z s * g (readLinks s) ∂city _) / v = expectation b w O ∧
      Integrable (fun s => ‖z s‖ * ‖g (readLinks s)‖^2) (city _) ∧
      4 * (∫ s, ‖z s‖ * ‖g (readLinks s)‖^2 ∂city _) / ‖v‖ ≤ ‖expectation b w A‖ ∧
      ∀ U, 4 * ‖g U‖^2 ≤ r^2 * ‖expectation b w A‖ := by
  intro O A v r
  have ho : Tame O := (Reflection.latticeField_tame _ _).mul (Reflection.latticeField_tame _ _)
  obtain ⟨g,hg,hz',_⟩ := retainedBeam_continuous G m B β i d h ho
  obtain ⟨hn,hi,he,hq,hb⟩ := retainedBeam_quotient G m B β i (d+1) h x y hd ρ σ α τ υ γ z hz
  let F := fun s => retainedBeam G m B β i (d+1) b w O s / z s
  have hf : ∀ᵐ s ∂city _, F s = g (readLinks s) := by
    filter_upwards [hz] with s hs
    unfold F
    rw [hg,hs]
  have h₁ : (fun s => z s * F s) =ᵐ[city _] (fun s => z s * g (readLinks s)) :=
    hf.mono fun s hs => congrArg (z s * ·) hs
  have h₂ : (fun s => ‖z s‖ * ‖F s‖^2) =ᵐ[city _] (fun s => ‖z s‖ * ‖g (readLinks s)‖^2) :=
    hf.mono fun s hs => congrArg (fun c => ‖z s‖ * ‖c‖^2) hs
  refine ⟨hn,g,?_,hi.congr h₁,?_,hq.congr h₂,?_,?_⟩
  · filter_upwards [hz] with s hs
    rw [hs]
    exact hz' s
  · rw [← integral_congr_ae h₁]
    exact he
  · rw [← integral_congr_ae h₂]
    exact hb
  · intro U
    let s : Orbit (cell m B R.L i) := (portLinks U,Classical.arbitrary _)
    change 4 * ‖g (readLinks s)‖^2 ≤ _
    rw [hg]
    exact (retainedBeam_uniform G m B β i d h hD x y hd ρ σ α τ υ γ s).2
end
end Paper.Occupied
