import Shell.Fade

/-! # The expansion of `φφ` at small distance

`Shells` collects the data of `ShellLimit` with chosen scaled profiles. `Err l j z` is the difference of the two sides of the expansion in the word
`l`. It fades. `eventually_beside`: scaled profiles at points of a compact set are beside the other supports from some level on. -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap (LabelClauses)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum)
open LatticeDag.Xi (Small Radial PhiExpansion)

namespace Shell

/-- Scaled profiles at points of `K` are beside the list. -/
theorem eventually_beside {Q Z : Set E4} (zn : Zone Q Z) {r : ℕ → ℝ} (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0)) {l : List Test}
    (hl : Sep Q Z l) {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ Q) (h : ∀ f ∈ l, Off Z K (tsupport f)) {χ : Test} (hχ : HasCompactSupport χ)
    {k : ℕ → E4 → Test} (e : ∀ j z, Scaled (r j) z χ (k j z)) : ∀ᶠ j in atTop, ∀ z ∈ K, Sep Q Z (k j z :: l) := by
  obtain ⟨s, s0, -, h1, h2⟩ := zn.room (fun f hf => (hl.1 f hf).1) hK hQ h
  filter_upwards [scaled_shrink r0 rl hχ e s0] with j hj z hz
  have sub : tsupport (k j z) ⊆ cthickening s K := (hj z).trans (near_cthickening K z hz)
  exact sep_cons.2 ⟨⟨scaled_compact (r0 j) (e j z) hχ, sub.trans h1, fun f hf => (h2 f hf).mono sub subset_rfl⟩, hl⟩

/-- Two scaled profiles at one point of `K` are beside each other and beside the list. -/
theorem eventually_pair {Q Z : Set E4} (zn : Zone Q Z) {r : ℕ → ℝ} (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0)) {l : List Test}
    (hl : Sep Q Z l) {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ Q) (h : ∀ f ∈ l, Off Z K (tsupport f)) {χ₁ χ₂ : Test} (c₁ : HasCompactSupport χ₁)
    (c₂ : HasCompactSupport χ₂) (d : Disjoint (tsupport χ₁) (tsupport χ₂)) {k₁ k₂ : ℕ → E4 → Test} (e₁ : ∀ j z, Scaled (r j) z χ₁ (k₁ j z))
    (e₂ : ∀ j z, Scaled (r j) z χ₂ (k₂ j z)) : ∀ᶠ j in atTop, ∀ z ∈ K, Sep Q Z (k₁ j z :: k₂ j z :: l) := by
  obtain ⟨t, t0, gap⟩ := zn.gap
  filter_upwards [eventually_beside zn r0 rl hl hK hQ h c₁ e₁, eventually_beside zn r0 rl hl hK hQ h c₂ e₂,
    scaled_shrink r0 rl c₁ e₁ (s := t / 3) (by positivity), scaled_shrink r0 rl c₂ e₂ (s := t / 3) (by positivity)] with j a b s₁ s₂ z hz
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := sep_cons.1 (a z hz)
  refine sep_cons.2 ⟨⟨a1, a2, fun f hf => ?_⟩, b z hz⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · intro x hx y hy q
    have nx := s₁ z hx
    have ny := s₂ z hy
    rw [mem_closedBall, dist_eq_norm] at nx ny
    have : ‖x - y‖ < t := by
      calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
        _ < t := by linarith
    have e := sub_eq_zero.1 (gap _ q this)
    exact Set.disjoint_left.1 (scaled_disjoint (e₁ j z) (e₂ j z) d) hx (e ▸ hy)
  · exact a3 f hf

variable {T : Theory} {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L} {r : ℕ → ℝ} {χ₁ χ₂ ψ : Test} {h₁ h₂ e : ℕ → E4 → Test} {D : ℕ → T.L}

/-- The two sides of the expansion of `φφ` differ by this. -/
def Err (ω : Word T.L → ℂ) (h₁ h₂ e : ℕ → E4 → Test) (D : ℕ → T.L) (l : Word T.L) (j : ℕ) (z : E4) : ℂ :=
  ω ((T.φ, h₁ j z) :: (T.φ, h₂ j z) :: l) - ω [(T.φ, h₁ j z), (T.φ, h₂ j z)] * ω l - ω ((D j, e j z) :: l)

structure Shells (T : Theory) (ω : Word T.L → ℂ) (ch : Module.End ℂ T.L) (r : ℕ → ℝ) (χ₁ χ₂ ψ : Test) (h₁ h₂ e : ℕ → E4 → Test)
    (D : ℕ → T.L) : Prop where
  lab : LabelClauses T
  vac : EuclideanVacuum T ω ch
  r0 : ∀ j, 0 < r j
  rl : Tendsto r atTop (𝓝 0)
  sep : SepA [χ₁, χ₂]
  cψ : HasCompactSupport ψ
  rad₁ : Radial χ₁
  rad₂ : Radial χ₂
  rad : Radial ψ
  one : ∫ x, ψ x = 1
  s₁ : ∀ j z, Scaled (r j) z χ₁ (h₁ j z)
  s₂ : ∀ j z, Scaled (r j) z χ₂ (h₂ j z)
  s : ∀ j z, Scaled (r j) z ψ (e j z)
  dim : ∀ j, D j ∈ T.dim 12
  err : ∀ (l : Word T.L) (K : Set E4), IsCompact K → SepA (tests l) → (∀ f ∈ tests l, Disjoint K (tsupport f)) → Fade (Err ω h₁ h₂ e D l) K

theorem sepA_two {f g : Test} : SepA [f, g] ↔ HasCompactSupport f ∧ HasCompactSupport g ∧ Disjoint (tsupport f) (tsupport g) := by
  simp [SepA, and_assoc]

namespace Shells

variable (S : Shells T ω ch r χ₁ χ₂ ψ h₁ h₂ e D)
include S

theorem beside {l : List Test} (hl : SepA l) {K : Set E4} (hK : IsCompact K) (h : ∀ f ∈ l, Disjoint K (tsupport f)) :
    ∀ᶠ j in atTop, ∀ z ∈ K, SepA (e j z :: l) :=
  (eventually_beside zoneA S.r0 S.rl (sepA_iff.1 hl) hK (Set.subset_univ _) (fun f hf => off_zero.2 (h f hf)) S.cψ S.s).mono
    fun _ h z hz => sepA_iff.2 (h z hz)

theorem beside₂ {l : List Test} (hl : SepA l) {K : Set E4} (hK : IsCompact K) (h : ∀ f ∈ l, Disjoint K (tsupport f)) :
    ∀ᶠ j in atTop, ∀ z ∈ K, SepA (h₁ j z :: h₂ j z :: l) := by
  obtain ⟨c1, c2, d⟩ := sepA_two.1 S.sep
  exact (eventually_pair zoneA S.r0 S.rl (sepA_iff.1 hl) hK (Set.subset_univ _) (fun f hf => off_zero.2 (h f hf)) c1 c2 d S.s₁ S.s₂).mono
    fun _ h z hz => sepA_iff.2 (h z hz)

theorem two (j : ℕ) (z : E4) : SepA [h₁ j z, h₂ j z] := by
  obtain ⟨c1, c2, d⟩ := sepA_two.1 S.sep
  exact sepA_two.2 ⟨scaled_compact (S.r0 j) (S.s₁ j z) c1, scaled_compact (S.r0 j) (S.s₂ j z) c2, scaled_disjoint (S.s₁ j z) (S.s₂ j z) d⟩

theorem small {n : ℕ} {V : ℕ → T.L} (hV : ∀ j, V j ∈ T.dim n) (h : Van ω e V) : Small V :=
  small_of_van S.vac S.r0 S.rl S.cψ S.one S.s (S.lab.spaces.dim_finite n) hV h

end Shells

/-- The scaled profiles exist, so the leaf's data give `Shells`. -/
theorem exists_shells (lab : LabelClauses T) (vac : EuclideanVacuum T ω ch) (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0))
    (sep : SepA [χ₁, χ₂]) (cψ : HasCompactSupport ψ) (rad₁ : Radial χ₁) (rad₂ : Radial χ₂) (rad : Radial ψ) (one : ∫ x, ψ x = 1)
    (dim : ∀ j, D j ∈ T.dim 12) (ex : PhiExpansion T ω r χ₁ χ₂ ψ D) : ∃ h₁ h₂ e, Shells T ω ch r χ₁ χ₂ ψ h₁ h₂ e D := by
  choose h₁ q1 using fun (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (r0 j) z χ₁
  choose h₂ q2 using fun (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (r0 j) z χ₂
  choose e q3 using fun (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (r0 j) z ψ
  refine ⟨h₁, h₂, e, lab, vac, r0, rl, sep, cψ, rad₁, rad₂, rad, one, q1, q2, q3, dim, fun l K hK hl h => ?_⟩
  obtain ⟨C, hC⟩ := ex h₁ h₂ e q1 q2 q3 l K hK hl h
  exact Fade.of_rate rl (by norm_num) hC

end Shell
