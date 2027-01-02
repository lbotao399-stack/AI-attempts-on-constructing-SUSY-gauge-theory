import ForestBalance

/-! # Matching retained contractions with a history having exact partition balance -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

theorem pushContraction_congr {a b : Side} (T : RG.StepData (More a) (More b)) (β : ℝ)
    {f g : Orbit b → ℂ} (h : f =ᵐ[city b] g) :
    pushContraction T β f = pushContraction T β g := by
  funext s
  exact integral_congr_ae (h.mono fun u hu => congrArg (T.density β u.1 s.1 • ·) hu)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i : ℕ)

theorem goldPush_congr (d lag : ℕ) {f g : Orbit (cell m B R.L (i+d)) → ℂ}
    (h : f =ᵐ[city _] g) :
    goldPush G m B β i d lag f =ᵐ[city _] goldPush G m B β i d lag g := by
  cases d with
  | zero => exact h
  | succ d =>
    rw [goldPush,goldPush,pushContraction_congr _ _ h]

theorem goldPush_identify (d lag : ℕ) (f : ∀ j, Orbit (cell m B R.L j) → ℂ)
    (hp : ∀ᵐ u ∂city _, 0 ≤ f (i+d) u)
    (hne : (∫ u, f (i+d) u ∂city _) ≠ 0)
    (ht : ∀ j ≤ i+d, (∫ u, f j u ∂city _) = ∫ u, f (i+d) u ∂city _)
    (hs : ∀ j < i+d, ∀ᵐ u ∂city _, f j u =
      pushContraction (G.op (i+d+lag-1-j) (kint m B R.L j)) (β (j+1)) (f (j+1)) u ∨ f j u = 0) :
    f i =ᵐ[city _] goldPush G m B β i d lag (f (i+d)) := by
  induction d generalizing lag with
  | zero => exact ae_eq_refl _
  | succ d ih =>
    have he := hs (i+d) (by omega)
    rw [show i+(d+1)+lag-1-(i+d) = lag by omega] at he
    have h₁ := pushContraction_balanced _ _ (gold_kernel G m B β (i+d) lag)
      hp he (ht _ (by omega)) hne
    have h₂ : ∀ᵐ u ∂city _, 0 ≤ f (i+d) u := by
      filter_upwards [h₁] with u hu
      rw [hu]
      exact pushContraction_nonneg _ _ _ hp _
    have h₃ := ih (lag+1) h₂ (ne_of_eq_of_ne (ht _ (by omega)) hne)
      (fun j hj => (ht j (by omega)).trans (ht _ (by omega)).symm) (by
        intro j hj
        rw [show i+d+(lag+1)-1-j = i+(d+1)+lag-1-j by omega]
        exact hs j (by omega))
    exact h₃.trans (goldPush_congr G m B β i d (lag+1) h₁)

theorem retainedBeam_identify (d : ℕ) {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+d)) b w)
    (f : ∀ j, Orbit (cell m B R.L j) → ℂ)
    (hb : f (i+d) = sourceBeam b w (fun _ => 1))
    (ht : ∀ j ≤ i+d, (∫ u, f j u ∂city _) = ∫ u, f (i+d) u ∂city _)
    (hs : ∀ j < i+d, ∀ᵐ u ∂city _, f j u =
      pushContraction (G.op (i+d-1-j) (kint m B R.L j)) (β (j+1)) (f (j+1)) u ∨ f j u = 0) :
    f i =ᵐ[city _] retainedBeam G m B β i d b w (fun _ => 1) := by
  rw [retainedBeam,← hb]
  refine goldPush_identify G m B β i d 0 f ?_ ?_ ht hs
  · rw [hb]
    refine ae_of_all _ fun u => ?_
    rw [sourceBeam,seaDensity]
    by_cases hz : wilsonWeight b w (readLinks u) = 0
    · simp [hz]
    have hu := (h.admissible _ hz).1
    rw [amplitude,map_one,YM.CF.act_one,physical_vacuum _ _ hu]
    exact mul_nonneg (Complex.zero_le_real.mpr (h.nonneg _)) (gluino_nonneg _ _ hu)
  · rw [hb,(sourceBeam_read h (tame_const 1)).2]
    exact (h.finite (tame_const 1)).2
end
end Paper.Occupied
