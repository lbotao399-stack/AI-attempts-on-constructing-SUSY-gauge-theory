import ShearWord
import OddMixture
import SigmaLaw

/-! # Odd renormalized chiral products in the time ordering of the target -/
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory Filter
open scoped Topology SchwartzMap Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {r : ℕ}

theorem ordered_sites_injective (a : ℝ) (x : Fin r → Lattice N)
    (f : 𝓢(Fin r → Space,ℂ)) (hf : TimeOrdered f)
    (hx : f (fun j => position a (x j)) ≠ 0) : Function.Injective x := by
  have h : StrictAnti (fun j => position a (x j) 3) := hf.2 (subset_tsupport _ hx)
  intro i j e
  exact h.injective (congrArg (fun z => position a z 3) e)

theorem separated_bilinears_zero (β : ℝ) (w : SU2 → ℝ)
    (h : ∀ U : GaugeField (N*2), wilsonWeight β w U ≠ 0 →
      Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*k)
    (a : ℝ) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j α, Z (.bilinear b) (.strength i j α) = 0)
    (hr : Odd r) (u : Fin r → Bool) (f : (Fin r → Space) → ℂ)
    (hf : ∀ x : Fin r → Lattice N, f (fun j => position a (x j)) ≠ 0 → Function.Injective x) :
    latticeCorrelation (N:=N) a β w Z (fun j => .bilinear (u j)) f = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : f (fun j => position a (x j)) = 0
  · rw [hx,mul_zero,zero_mul]
  have hn := List.nodup_ofFn_ofInjective (hf x hx)
  refine mul_eq_zero_of_right _ ?_
  change latticeIntegral β w (column x (fun j => .bilinear (u j)) Z) /
    latticeIntegral (N:=N) β w (fun _ => 1) = 0
  refine (congrArg (fun z : ℂ => z / latticeIntegral (N:=N) β w (fun _ => 1)) ?_).trans (zero_div _)
  unfold latticeIntegral
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  by_cases hw : wilsonWeight β w U = 0
  · simp [hw]
  obtain ⟨hreg,k,hk⟩ := h U hw
  refine mul_eq_zero_of_right _ (odd_bilinear_column (opposite N) (fermionLinks U) U x u Z hZ ?_)
  intro v hv
  have he : v.length = r := by simpa using congrArg List.length hv
  exact physical_odd_bilinears _ _ hreg hk U v (hv.symm ▸ hn) (he.symm ▸ hr)

theorem ordered_bilinears_zero (β : ℝ) (w : SU2 → ℝ)
    (h : ∀ U : GaugeField (N*2), wilsonWeight β w U ≠ 0 →
      Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*k)
    (a : ℝ) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j α, Z (.bilinear b) (.strength i j α) = 0)
    (hr : Odd r) (u : Fin r → Bool) (f : 𝓢(Fin r → Space,ℂ)) (hf : TimeOrdered f) :
    latticeCorrelation (N:=N) a β w Z (fun j => .bilinear (u j)) f = 0 :=
  separated_bilinears_zero β w h a Z hZ hr u f (fun x => ordered_sites_injective a x f hf)

theorem supported_index_four :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
      ∀ (M : ℕ+) (β : ℝ) (w : SU2 → ℝ), (∀ g, w g ≠ 0 → size g ≤ ε) →
      ∀ U : GaugeField (M*2*B*2), wilsonWeight β w U ≠ 0 →
      Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex (opposite (M*2*B)) (fermionLinks U) = 4*k := by
  obtain ⟨B₀,hB⟩ := index_multiple
  refine ⟨B₀,fun B h => ?_⟩
  obtain ⟨ε,he,hi⟩ := hB B h
  refine ⟨ε,he,fun M β w hw => ?_⟩
  intro U hu
  apply hi M (opposite _) U
  have hp : ∀ y (i j : Fin 4), i < j → size (plaquette U y i j) ≤ ε := by
    intro y i j hij
    have h' := (Finset.prod_ne_zero_iff.mp hu) (y,i,j) (Finset.mem_univ _)
    rw [if_pos hij] at h'
    exact hw _ (right_ne_zero_of_mul h')
  intro y i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp y i j hlt
  · rw [plaquette_flip]
    exact (size_inv _).le.trans (hp y j i hgt)

/-- The index theorem provides the admissibility radius. Both regulators can use it.
The estimate is exact even before taking limits and allows different mixing matrices. -/
theorem odd_bilinear_regulators :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
      ∀ (M : ℕ+) (a β : ℝ) (w : SU2 → ℝ), (∀ g, w g ≠ 0 → size g ≤ ε) →
      ∀ (Z : Matrix Field Field ℂ), (∀ b i j α, Z (.bilinear b) (.strength i j α) = 0) →
      ∀ {k : ℕ}, Odd k → ∀ (u : Fin k → Bool) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
        latticeCorrelation (N:=M*2*B) a β w Z (fun j => .bilinear (u j)) f = 0 := by
  obtain ⟨B₀,hB⟩ := supported_index_four
  refine ⟨B₀,fun B h => ?_⟩
  obtain ⟨ε,he,hi⟩ := hB B h
  refine ⟨ε,he,fun M a β w hw Z hZ k hk u f hf =>
    ordered_bilinears_zero β w (hi M β w hw) a Z hZ hk u f hf⟩

theorem odd_bilinear_limits :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
      ∀ (M : ℕ → ℕ+) (a β b t : ℕ → ℝ)
        (c : SU2 → ℝ) (_ : IsCutoff c), (∀ g, c g ≠ 0 → size g ≤ ε) →
      (∀ᶠ n in atTop, t n ≤ ε) → ∀ (clip : YM.RG.Clip)
        (Z W : ℕ → Matrix Field Field ℂ),
      (∀ n (l m : Field), ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0) →
      (∀ n (l m : Field), ¬ (l.fermionic ↔ m.fermionic) → W n l m = 0) →
      ∀ {k : ℕ}, Odd k → ∀ (u : Fin k → Bool) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      Tendsto (fun n => latticeCorrelation (N:=M n*2*B) (a n) (β n) c (Z n)
        (fun j => .bilinear (u j)) f) atTop (𝓝 0) ∧
      Tendsto (fun n => latticeCorrelation (N:=M n*2*B) (a n) 0
        (actionCutoff (t n) (b n) (flowAction clip)) (W n) (fun j => .bilinear (u j)) f)
        atTop (𝓝 0) := by
  obtain ⟨B₀,H⟩ := odd_bilinear_regulators
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,h⟩ := H B hB
  refine ⟨ε,he,fun M a β b t c _ hc ht clip Z W hZ hW k hk u f hf => ⟨?_,?_⟩⟩
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (h (M n) (a n) (β n) c hc (Z n) (fun _ _ _ _ => hZ n _ _ (by simp [Field.fermionic]))
      hk u f hf).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with n hn
    refine (h (M n) (a n) 0 (actionCutoff (t n) (b n) (flowAction clip)) ?_
      (W n) (fun _ _ _ _ => hW n _ _ (by simp [Field.fermionic])) hk u f hf).symm
    intro g hg
    exact (show size g ≤ t n from le_of_not_gt fun hgt =>
      hg (if_neg (not_le_of_gt hgt))).trans hn

end
end Paper.Occupied
