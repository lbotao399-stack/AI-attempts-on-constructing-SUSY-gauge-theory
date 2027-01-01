import TargetReconstruction.ConservedFromBreaking.Nodes

namespace TargetReconstruction.Ward
open Paper Filter
noncomputable section

variable {N : ℕ+} {P : Lattice N → Prop} {A B : GaugeField (N*2) → Grassmann N}

/-- The observable is smooth and has no variation at the specified sites. -/
structure Quiet (P : Lattice N → Prop) (A : GaugeField (N*2) → Grassmann N) : Prop where
  smooth : Smooth A
  zero : ∀ x, P x → ∀ t α U, variation t x α A U = 0

private theorem Quiet.add (h : Quiet P A) (k : Quiet P B) : Quiet P (fun U => A U + B U) := by
  refine ⟨h.smooth.add k.smooth, ?_⟩
  intro x hx t α U
  have dl : ∀ e a, linkSlope e a (fun V => A V + B V) U =
      linkSlope e a A U + linkSlope e a B U := fun e a =>
    (h.smooth.add k.smooth).slope_eq ((h.smooth.slope e a U).add (k.smooth.slope e a U))
  calc
    _ = variation t x α A U + variation t x α B U := by
      simp only [variation, dl, add_mul, map_add, smul_add, Finset.sum_add_distrib]
      exact add_add_add_comm _ _ _ _
    _ = 0 := by rw [h.zero x hx, k.zero x hx, add_zero]

private theorem Quiet.mul (h : Quiet P A) (k : Quiet P B) : Quiet P (fun U => A U * B U) := by
  refine ⟨h.smooth.mul k.smooth, ?_⟩
  intro x hx t α U
  rw [variation_mul h.smooth k.smooth, k.zero x hx, h.zero x hx, mul_zero, zero_mul, add_zero]

private theorem Quiet.sum {ι : Type} (s : Finset ι) (G : ι → GaugeField (N*2) → Grassmann N)
    (h : ∀ i, Quiet P (G i)) : Quiet P (fun U => ∑ i ∈ s, G i U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨smooth_const _, ?_⟩
    intro x _ t α U
    simp only [variation, linkSlope_const, zero_mul, map_zero, smul_zero,
      Finset.sum_const_zero, add_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

set_option maxHeartbeats 600000 in
private theorem quietScale (h : Smooth A) (r : ℂ)
    (hz : ∀ x, P x → r ≠ 0 → ∀ t α U, variation t x α A U = 0) :
    Quiet P (fun U => r • A U) := by
  have hs : Smooth (fun U => r • A U) := h.map (r • LinearMap.id)
  refine ⟨hs, ?_⟩
  intro x hx t α U
  have dl : ∀ e a, linkSlope e a (fun V => r • A V) U = r • linkSlope e a A U :=
    fun e a => hs.slope_eq ((h.slope e a U).map (r • LinearMap.id))
  calc
    _ = r • variation t x α A U := by
      simp only [variation, dl, map_smul, smul_mul_assoc, smul_add, Finset.smul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun a _ => smul_comm _ _ _)
    _ = 0 := by
      by_cases hr : r = 0
      · rw [hr, zero_smul]
      · rw [hz x hx hr, smul_zero]

private def period (d : ℝ) (m : Fin 4 → ℤ) : Space :=
  d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)

private theorem wrappedFar {d ε : ℝ} {g : Test} {X Y : Space}
    (h : ∀ z ∈ tsupport g, ∀ m, ε ≤ ‖z - X - period d m‖)
    (b : Bool) (hb : wrapped d b g Y ≠ 0) (m : Fin 4 → ℤ) :
    ε ≤ ‖X - Y - period d m‖ := by
  have hsome : ∃ k, g (Y + period d k) ≠ 0 := by
    by_contra! he
    apply hb
    unfold wrapped
    refine Eq.trans (tsum_congr ?_) (show (∑' _ : Fin 4 → ℤ, (0 : ℂ)) = 0 by simp)
    intro k
    split
    · exact he k
    · rfl
  obtain ⟨k,hk⟩ := hsome
  have eq : period d (k - m) = period d k - period d m := by
    ext i
    simp [period, mul_sub]
  have hh := h _ (subset_tsupport g hk) (k - m)
  rw [eq, show Y + period d k - X - (period d k - period d m) = -(X - Y - period d m) by abel,
      norm_neg] at hh
  exact hh

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℝ}

private theorem quietProduct (F : SiteFields o N) (w : Word V)
    (h : ∀ e ∈ w, Quiet P (F.smeared d e.1 e.2)) :
    Quiet P (fun U => (w.map fun e => F.smeared d e.1 e.2 U).prod) := by
  induction w with
  | nil =>
    change Quiet P (fun _ => 1)
    refine ⟨smooth_const _, ?_⟩
    intro x _ t α U
    simp only [variation, linkSlope_const, zero_mul, Paper.deriv_one, smul_zero,
      Finset.sum_const_zero, add_zero]
  | cons e w ih =>
    exact (h e List.mem_cons_self).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem quietWord {M : ℕ → ℕ+} {F : ∀ n, SiteFields o (M n)} (hs : SmoothFields F)
    (hn : NearFields F d) {w : Word V} {f : Test} (hw : Separate d (w ++ [(0,f)])) :
    ∀ᶠ n in atTop, Quiet (fun x => f (position (d / M n) x) ≠ 0)
      (fun U => (w.map fun e => (F n).smeared d e.1 e.2 U).prod) := by
  obtain ⟨ε, he, _, hp⟩ := hw
  have hc := (List.pairwise_append.mp hp).2.2
  suffices ∀ᶠ n in atTop, ∀ e ∈ w, Quiet (fun x => f (position (d / M n) x) ≠ 0)
      ((F n).smeared d e.1 e.2) from this.mono fun n h => quietProduct (F n) w h
  apply (eventually_all_finite (List.finite_toSet w)).mpr
  intro e h
  have hc' := hc e h (0,f) (by simp)
  filter_upwards [hs e.1, hs (o.par e.1), hn e.1 ε he, hn (o.par e.1) ε he]
    with n h₁ h₂ k₁ k₂
  unfold SiteFields.smeared
  refine Quiet.sum _ (fun y U => ((d / M n : ℝ) : ℂ)^4 •
    (wrapped d true e.2 (position (d / M n) y) • (F n).φ e.1 y U +
     wrapped d false e.2 (position (d / M n) y) • (F n).φ (o.par e.1) y U)) ?_
  intro y
  let P := fun x : Lattice (M n) => f (position (d / M n) x) ≠ 0
  have far (x) (hx : P x) (b) (hb : wrapped d b e.2 (position (d / M n) y) ≠ 0) :=
    wrappedFar (d := d) (ε := ε) (X := position (d / M n) x)
      (fun z hz m => hc' z hz _ (subset_tsupport f hx) m) b hb
  have u := quietScale (P := P) (h₁ y) (wrapped d true e.2 (position (d / M n) y))
    (fun x hx hb => k₁ x y (far x hx true hb))
  have v := quietScale (P := P) (h₂ y) (wrapped d false e.2 (position (d / M n) y))
    (fun x hx hb => k₂ x y (far x hx false hb))
  exact quietScale (u.add v).smooth _ (fun x hx _ => (u.add v).zero x hx)

end
end TargetReconstruction.Ward
