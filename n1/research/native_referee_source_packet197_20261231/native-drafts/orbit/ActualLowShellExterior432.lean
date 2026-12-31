import ActualHighFiniteGeneration432
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Literal outer-shell expression on the actual lower word.
Finite Fubini identifies value G with the same point charge, and
local conservation already proves independence of the enclosing
cutoff. The old lower exterior limit, not high Ward, supplies zero. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex MeasureTheory Filter Flux.Bump Rotation.Boxes
open scoped Topology ContDiff BigOperators SchwartzMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V}

def actualWordWeight (w : Word V) (y : Fin w.length → Space) : ℂ :=
  ∏ j, (w.get j).2 (y j)

def actualWordLabels (w : Word V) : Fin w.length → V :=
  fun j => (w.get j).1

/-- Literal single-shell term, with no illicit coincident
distribution integral: the supplied integrability is on the
product space of this actual compact separated word. -/
theorem actualConsValueFubini (G : Points V) (e : V × Test) (w : Word V)
    (hi : Integrable (fun p : Space × (Fin w.length → Space) =>
      e.2 p.1 * actualWordWeight w p.2 *
      G (w.length+1) (Fin.cons p.1 p.2) (Fin.cons e.1 (actualWordLabels w)))
      ((volume : Measure Space).prod (volume : Measure (Fin w.length → Space)))) :
    value G (e::w) = ∫ y, actualWordWeight w y *
      ∫ p, e.2 p * G (w.length+1) (Fin.cons p y) (Fin.cons e.1 (actualWordLabels w)) := by
  unfold value
  simp only [List.length_cons]
  rw [← ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (w.length+1) => (volume : Measure Space)) 0).symm).integral_comp']
  have he (p : Space × (Fin w.length → Space)) :
      (∏ j : Fin (w.length+1),
        ((e::w).get j).2 (((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (w.length+1) => Space) 0).symm p) j)) *
        G (w.length+1) ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (w.length+1) => Space) 0).symm p)
          (fun j => ((e::w).get j).1) =
        e.2 p.1 * actualWordWeight w p.2 *
          G (w.length+1) (Fin.cons p.1 p.2)
            (Fin.cons e.1 (actualWordLabels w)) := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero,
      Fin.prod_univ_succ]
    have hlabel : (fun j : Fin (w.length+1) => ((e::w).get j).1) =
        Fin.cons e.1 (actualWordLabels w) := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ i => simp [actualWordLabels]
    rw [hlabel]
    simp [actualWordWeight]
  simp only [he]
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by ring

/-- For precisely the eight literal compact derivative profiles,
the normalized outer word shell is the weighted integral of the
pointwise angular charge. The Fubini/integral operands are finite
and hold on the actual separated support (not generic diagonal
values). -/
theorem actualShellValueFubini (G : Points V) (T : Fin 4 → Fin 4 → V)
    (ρ σ : Fin 4) (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Word V)
    (hi : ∀ j : ShellIndex,
      Integrable (fun p : Space × (Fin w.length → Space) =>
        (actualAngularEntry T ρ σ f hf hc j).2 p.1 *
        actualWordWeight w p.2 *
        G (w.length+1) (Fin.cons p.1 p.2)
          (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w)))
        ((volume : Measure Space).prod (volume : Measure (Fin w.length → Space))))
    (hrow : ∀ j : ShellIndex, Integrable (fun y =>
      actualWordWeight w y * ∫ p,
      (actualAngularEntry T ρ σ f hf hc j).2 p *
        G (w.length+1) (Fin.cons p y)
          (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w))))
    (hinner : ∀ y, actualWordWeight w y ≠ 0 → ∀ j : ShellIndex,
      Integrable fun p =>
        (actualAngularEntry T ρ σ f hf hc j).2 p *
        G (w.length+1) (Fin.cons p y)
          (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w))) :
    actualShellValue G T ρ σ f hf hc w =
      ∫ y, actualWordWeight w y *
        charge f (centered G T ρ σ y (actualWordLabels w) 0) := by
  have hterm (j : ShellIndex) :=
    actualConsValueFubini G (actualAngularEntry T ρ σ f hf hc j) w (hi j)
  unfold actualShellValue
  simp only [hterm]
  have hout :
      (∑ j : ShellIndex, angularSign j * (∫ y,
        actualWordWeight w y * ∫ p,
          (actualAngularEntry T ρ σ f hf hc j).2 p *
            G (w.length+1) (Fin.cons p y)
              (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w)))) =
        ∑ j : ShellIndex, ∫ y, angularSign j *
          (actualWordWeight w y * ∫ p,
            (actualAngularEntry T ρ σ f hf hc j).2 p *
              G (w.length+1) (Fin.cons p y)
                (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w))) := by
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [hout,← integral_finsetSum _ (fun j _ => (hrow j).const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : actualWordWeight w y = 0
    · simp [hy]
    · -- Keep the actual two moments with opposite signs in a finite
      -- sum before moving the single p integral outside the row sum.
      let F (j : ShellIndex) (p : Space) : ℂ :=
        (actualAngularEntry T ρ σ f hf hc j).2 p *
          G (w.length+1) (Fin.cons p y)
            (Fin.cons (actualAngularEntry T ρ σ f hf hc j).1 (actualWordLabels w))
      have hF (j : ShellIndex) : Integrable (F j) := hinner y hy j
      have hs : (∑ j : ShellIndex, angularSign j * (actualWordWeight w y * ∫ p, F j p)) =
          actualWordWeight w y * ∫ p, ∑ j : ShellIndex, angularSign j * F j p := by
        rw [integral_finsetSum _ (fun j _ => (hF j).const_mul _),Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        ring
      change (∑ j : ShellIndex, angularSign j * (actualWordWeight w y * ∫ p, F j p)) = _
      rw [hs]
      apply congrArg (fun t : ℂ => actualWordWeight w y * t)
      unfold charge
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool,angularSign,actualAngularEntry,F,if_true,if_false,
          one_mul,neg_one_mul]
        unfold density centered moment stress
        simp only [map_zero,sub_zero,Complex.real_smul,coord]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro μ _
        have hp (ρ' μ' : Fin 4) :
            actualAngularProfile f hf hc ρ' μ' p =
              (coord ρ' p) * (fderiv ℝ f p (EuclideanSpace.single μ' 1) : ℂ) := rfl
        simp only [hp]
        ring

/-- Exact old lower shell theorem at a finite enclosing cutoff from
the actual old exterior limit, using the compact point Fubini
binding and fixed finite contacts. No assumption of zero on the
higher fields. All 'same' equations below refer to the literal
old/new common low coefficient comparison. -/
theorem actualLowShellZeroFromExterior
    (h : RightAngles o G) (T : Fin 4 → Fin 4 → V)
    (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (l : StressLaws o G T S n) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Word V)
    (hcover : ∀ y, actualWordWeight w y ≠ 0 →
      Function.Injective y ∧ ∀ i, f =ᶠ[𝓝 (y i)] 1)
    (hvalue : actualShellValue G T ρ σ f hf hc w =
      ∫ y, actualWordWeight w y *
        charge f (centered G T ρ σ y (actualWordLabels w) 0))
    (outer : ℕ → ℂ)
    (oldLimit : Tendsto outer atTop (𝓝 0))
    -- common law plus the actual Fubini identity on each enclosing R
    (sameOld : ∀ᶠ r in atTop, ∃ (g : Space → ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y, actualWordWeight w y ≠ 0 → ∀ i, g =ᶠ[𝓝 (y i)] 1) ∧
      outer r = ∫ y, actualWordWeight w y *
        charge g (centered G T ρ σ y (actualWordLabels w) 0)) :
    actualShellValue G T ρ σ f hf hc w = 0 := by
  have he : outer =ᶠ[atTop] fun _ => actualShellValue G T ρ σ f hf hc w := by
    filter_upwards [sameOld] with r hr
    obtain ⟨g,hg,hgc,hgon,hgr⟩ := hr
    rw [hgr,hvalue]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : actualWordWeight w y = 0
      · simp [hy]
      · obtain ⟨hy',hfon⟩ := hcover y hy
        rw [actual_full_shell_point h T S n l ρ σ y (actualWordLabels w)
            hy' hg hgc (hgon y hy),
          actual_full_shell_point h T S n l ρ σ y (actualWordLabels w)
            hy' hf hc hfon]
  exact tendsto_nhds_unique tendsto_const_nhds (oldLimit.congr' he)

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualConsValueFubini
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualShellValueFubini
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualLowShellZeroFromExterior
