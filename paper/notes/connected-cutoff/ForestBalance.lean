import GoldSource

/-! # Recover the native scalar transport directly from Step 13 balance

A nonintegrable fibre would make Lean's vector integral zero. The
contracted integral against a positive kernel cannot lose mass on
a set of positive measure when both partitions agree. This argument
uses no uniform vector envelope.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section

private theorem no_loss {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hg : Integrable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : ∀ᵐ x ∂μ, f x = g x ∨ f x = 0)
    (he : (∫ x, f x ∂μ) = ∫ x, g x ∂μ) (hne : (∫ x, f x ∂μ) ≠ 0) :
    f =ᵐ[μ] g := by
  have hi : Integrable f μ := by
    by_contra hn
    exact hne (integral_undef hn)
  have hn : ∀ᵐ x ∂μ, 0 ≤ g x - f x := by
    filter_upwards [hp,hf] with x hx hy
    rcases hy with h|h
    · rw [h,sub_self]
    · rwa [h,sub_zero]
  have h0 : ((∫ x, ‖g x - f x‖ ∂μ : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal,integral_congr_ae
      (show (fun x => (‖g x-f x‖:ℂ)) =ᵐ[μ] (fun x => g x - f x)
        from hn.mono fun x hx => (Complex.eq_coe_norm_of_nonneg hx).symm),
      integral_sub hg hi,he,sub_self]
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ (fun x => norm_nonneg (g x - f x))) (hg.sub hi).norm).mp
    (Complex.ofReal_eq_zero.mp h0)
  exact h.mono fun x hx => (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm

section Kernel
variable {a b : Side} (T : RG.StepData (More a) (More b)) (β : ℝ)
    (hp : T.IsKernel β SU.group)

theorem pushContraction_nonneg (f : Orbit b → ℂ) (h : ∀ᵐ u ∂city b, 0 ≤ f u)
    (s : Orbit a) : 0 ≤ pushContraction T β f s := by
  unfold pushContraction
  have he : ∀ᵐ u ∂city b, 0 ≤ T.density β u.1 s.1 • f u := by
    filter_upwards [h] with u hu
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (T.density_positive _ _ _)) hu
  have hn : (∫ u, T.density β u.1 s.1 • f u ∂city b) =
      ((∫ u, ‖T.density β u.1 s.1 • f u‖ ∂city b : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (he.mono fun _ hx => Complex.eq_coe_norm_of_nonneg hx)
  rw [hn,Complex.zero_le_real]
  exact integral_nonneg fun _ => norm_nonneg _

include hp in
theorem pushContraction_balanced {f : Orbit b → ℂ} {g : Orbit a → ℂ}
    (hf : ∀ᵐ u ∂city b, 0 ≤ f u)
    (hg : ∀ᵐ s ∂city a, g s = pushContraction T β f s ∨ g s = 0)
    (he : (∫ s, g s ∂city a) = ∫ u, f u ∂city b)
    (hn : (∫ u, f u ∂city b) ≠ 0) :
    g =ᵐ[city a] pushContraction T β f := by
  have hi : Integrable f (city b) := by
    by_contra h
    exact hn (integral_undef h)
  obtain ⟨hi',he'⟩ := pushContraction_balance T β hp hi
  exact no_loss hi' (ae_of_all _ (pushContraction_nonneg T β f hf)) hg
    (he.trans he'.symm) (ne_of_eq_of_ne he hn)
end Kernel

section Forest
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ)
include h k g he hd

theorem forest_push_or_zero (v : Orbit (mid b B) → Phys (mid b B))
    (v' : Orbit (mid a B) → Phys (mid a B))
    (hs : ∀ᵐ s ∂city _, v' s = ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city _) :
    ∀ᵐ s ∂city _, beamZ _ (v' s) = pushContraction T β (fun u => beamZ _ (v u)) s ∨
      beamZ _ (v' s) = 0 := by
  filter_upwards [hs] with s hs
  rw [hs]
  by_cases hi : Integrable (forestTransfer G T A D q d Q β M v j s) (city _)
  · left
    exact ((contraction (mid a B)).integral_comp_comm hi).symm.trans
      (forest_pushContraction P G T A D q d Q β M h k g he hd v s)
  · right
    rw [integral_undef hi]
    exact inner_zero_right _

theorem forest_balanced (hp : T.IsKernel β SU.group)
    (v : Orbit (mid b B) → Phys (mid b B))
    (v' : Orbit (mid a B) → Phys (mid a B))
    (hs : ∀ᵐ s ∂city _, v' s = ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city _)
    (hv : ∀ᵐ u ∂city _, 0 ≤ beamZ _ (v u))
    (ht : (∫ s, beamZ _ (v' s) ∂city _) = ∫ u, beamZ _ (v u) ∂city _)
    (hn : (∫ u, beamZ _ (v u) ∂city _) ≠ 0) :
    (fun s => beamZ _ (v' s)) =ᵐ[city _] pushContraction T β (fun u => beamZ _ (v u)) :=
  pushContraction_balanced T β hp hv
    (forest_push_or_zero P G T A D q d Q β M h k g he hd v v' hs) ht hn
end Forest
end
end Paper.Occupied
