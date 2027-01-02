import OddComparison
import FieldParity

/-! # Exact vanishing in the sector with odd fermion number -/
namespace Paper.Occupied
open Reflection ConnectedCutoff MeasureTheory
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ}

theorem productParity_count (v : List (Lattice N × Field)) :
    productParity v = true ↔ Odd ((v.map Prod.snd).countP fieldParity) := by
  induction v with
  | nil => simp [productParity]
  | cons p v ih =>
    rw [List.map_cons,List.countP_cons]
    rw [Nat.odd_iff] at ih ⊢
    rw [show productParity (p :: v) = (fieldParity p.2 ^^ productParity v) from rfl]
    cases he : fieldParity p.2 <;> cases hx : productParity v <;>
      simp [hx] at ih ⊢ <;> omega

theorem column_odd_statistics (x : Fin k → Lattice N) (l : Fin k → Field)
    (h : Odd ((List.ofFn l).countP fieldParity)) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (U : GaugeField (N*2)) : GrassParity true (column x l Z U) := by
  let v := List.ofFn fun i => (x i,l i)
  have he : v.map Prod.snd = List.ofFn l := by simp [v,Function.comp_def]
  have hp := fieldProduct_parity Z hZ v U
  rw [(productParity_count v).mpr (he.symm ▸ h)] at hp
  simpa only [v,fieldProduct,List.map_ofFn,Function.comp_def,mixedField,column] using hp

theorem lattice_odd_statistics (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (l : Fin k → Field) (h : Odd ((List.ofFn l).countP fieldParity))
    (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f = 0 := by
  refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
  change latticeIntegral β c (column x l Z) / latticeIntegral (N:=N) β c (fun _ => 1) = 0
  refine (congrArg (fun z : ℂ => z / latticeIntegral (N:=N) β c (fun _ => 1)) ?_).trans
    (zero_div _)
  unfold latticeIntegral
  exact integral_eq_zero_of_ae (ae_of_all _ fun U =>
    mul_eq_zero_of_right _ ((column_odd_statistics x l h Z hZ U).berezin_zero _))

theorem centered_odd_statistics (clip : YM.RG.Clip) (a β b : ℝ)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/2000)
    {c : SU2 → ℝ} (hc : FiniteLaw c) (Z W : Matrix Field Field ℂ)
    (hZ : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (hW : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → W i j = 0)
    (l : Fin k → Field) (h : Odd ((List.ofFn l).countP fieldParity))
    (f : (Fin k → Space) → ℂ) :
    centered_test (N:=N) clip a β b c t Z W l f = 0 := by
  have he := (centered_test_iff (N:=N) clip hc ht hs a β b Z W l f 0).mp (by
    simp only [lattice_odd_statistics _ _ _ Z hZ l h f,
      lattice_odd_statistics _ _ _ W hW l h f,sub_zero,norm_zero,le_refl])
  rw [zero_mul] at he
  exact norm_le_zero_iff.mp he


/-- The full one-point sector, for every time-ordered test in the target. -/
theorem one_point_comparison :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ (δ : ℝ) (c : SU2 → ℝ), 0 < δ ∧ IsCutoff c ∧
      ∀ (M : ℕ+) (clip : YM.RG.Clip) (a β b t : ℝ), 0 < t → t ≤ δ →
      ∀ (Z W : Matrix Field Field ℂ),
      (∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) →
      (∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → W l m = 0) →
      ∀ (l : Fin 1 → Field) (f : 𝓢(Fin 1 → Space,ℂ)), TimeOrdered f →
      latticeCorrelation (N:=M*2*B) a β c Z l f = 0 ∧
      latticeCorrelation (N:=M*2*B) a 0 (actionCutoff t b (flowAction clip)) W l f = 0 ∧
      centered_test (N:=M*2*B) clip a β b c t Z W l f = 0 := by
  obtain ⟨B₀,H⟩ := odd_bilinear_comparison
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨δ,c,hd,hc,h⟩ := H B hB
  refine ⟨min δ (1/2000),c,lt_min hd (by norm_num),hc,
    fun M clip a β b t ht ht' Z W hZ hW l f hf => ?_⟩
  rw [show l = fun _ => l 0 from funext fun i => congrArg l (Subsingleton.elim i 0)]
  cases l 0 with
  | bilinear u =>
    exact h M clip a β b t ht (le_min_iff.mp ht').1 Z W hZ hW odd_one (fun _ => u) f hf
  | strength i j α =>
    have ho : Odd ((List.ofFn fun _ : Fin 1 => Field.strength i j α).countP fieldParity) := by
      simp [List.ofFn_succ,fieldParity]
    exact ⟨lattice_odd_statistics a β c Z hZ _ ho f,
      lattice_odd_statistics a 0 _ W hW _ ho f,centered_odd_statistics clip a β b ht
        (le_min_iff.mp ht').2 (smooth_finite_law hc) Z W hZ hW _ ho f⟩

end
end Paper.Occupied
