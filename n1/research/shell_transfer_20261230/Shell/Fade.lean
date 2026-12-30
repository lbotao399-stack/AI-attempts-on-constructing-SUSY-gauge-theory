import Shell.Scale
import Shell.Finite

/-! # Coefficients that vanish in all separated words

`Fade F K`: the functions `F j` tend to zero uniformly on `K`. `Van r ψ D` says that the coefficient `D j`, smeared with the scaled profile `ψ` at `z`,
fades in each word with separated supports, uniformly for `z` in compact sets. If the `D j` lie in one space `T.dim n`, then `D j → 0`
(`small_of_van`). -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum)
open LatticeDag.Xi (Small)

namespace Shell

/-- Uniform convergence to zero on `K`. -/
def Fade (F : ℕ → E4 → ℂ) (K : Set E4) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ K, ‖F j z‖ ≤ ε

variable {F G : ℕ → E4 → ℂ} {K : Set E4}

theorem Fade.zero : Fade (fun _ _ => 0) K := fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le

theorem Fade.congr (h : Fade F K) (e : ∀ᶠ j in atTop, ∀ z ∈ K, F j z = G j z) : Fade G K := fun ε hε => by
  filter_upwards [h ε hε, e] with j h1 h2 z hz using h2 z hz ▸ h1 z hz

theorem Fade.add (h : Fade F K) (h' : Fade G K) : Fade (fun j z => F j z + G j z) K := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with j h1 h2 z hz
  exact (norm_add_le _ _).trans (by linarith [h1 z hz, h2 z hz])

theorem Fade.neg (h : Fade F K) : Fade (fun j z => -F j z) K := fun ε hε => by simpa only [norm_neg] using h ε hε

theorem Fade.sub (h : Fade F K) (h' : Fade G K) : Fade (fun j z => F j z - G j z) K := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Fade.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → E4 → ℂ} (h : ∀ i ∈ s, Fade (F i) K) : Fade (fun j z => ∑ i ∈ s, F i j z) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fade.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Fade.list_sum {ι : Type*} {F : ι → ℕ → E4 → ℂ} : ∀ l : List ι, (∀ i ∈ l, Fade (F i) K) → Fade (fun j z => (l.map fun i => F i j z).sum) K
  | [], _ => by simpa using Fade.zero
  | i :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h i (List.mem_cons_self)).add (Fade.list_sum l fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem Fade.of_rate {r : ℕ → ℝ} (rl : Tendsto r atTop (𝓝 0)) {C a : ℝ} (ha : 0 < a) (h : ∀ᶠ j in atTop, ∀ z ∈ K, ‖F j z‖ ≤ C * r j ^ a) :
    Fade F K := fun ε hε => by
  have t : Tendsto (fun j => C * r j ^ a) atTop (𝓝 0) := by
    have := (rl.rpow_const (p := a) (Or.inr ha.le)).const_mul C
    rwa [Real.zero_rpow ha.ne', mul_zero] at this
  filter_upwards [h, t.eventually_le_const hε] with j h1 h2 z hz using (h1 z hz).trans h2

variable {T : Theory} {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L} {r : ℕ → ℝ} {ψ : Test} {e : ℕ → E4 → Test}

/-- The coefficient `D` fades in every separated word. -/
def Van (ω : Word T.L → ℂ) (e : ℕ → E4 → Test) (D : ℕ → T.L) : Prop :=
  ∀ (l : Word T.L) (K : Set E4), IsCompact K → SepA (tests l) → (∀ f ∈ tests l, Disjoint K (tsupport f)) → Fade (fun j z => ω ((D j, e j z) :: l)) K

theorem off_zero {A B : Set E4} : Off {0} A B ↔ Disjoint A B := by
  simp only [Off, Set.mem_singleton_iff, sub_eq_zero, Set.disjoint_left]
  exact ⟨fun h x hx hy => h x hx x hy rfl, fun h x hx y hy q => h hx (q ▸ hy)⟩

/-- The functional of the first test on `g` smeared with the scaled profile tends to the value at `g`. -/
theorem smeared_limit (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0)) (cψ : HasCompactSupport ψ) (one : ∫ x, ψ x = 1)
    (he : ∀ j z, Scaled (r j) z ψ (e j z)) (ce : ∀ j, HasCompactSupport (e j 0)) {ℓ : Test → ℂ} {K : Set E4} {s : ℝ}
    (h : Loc K ℓ) (hK : IsClosed K) {g : Test} (hg : HasCompactSupport g) (s0 : 0 < s) (n : Near s (tsupport g) K) : Tendsto (fun j => ℓ (conv g (e j 0) hg (ce j))) atTop (𝓝 (ℓ g)) :=
  Loc.conv_limit h hK hg s0 n ce (fun j => (LatticeDag.Xi.scaled_integral (r0 j) (he j 0)).trans one)
    (B := ∫ x, ‖ψ x‖) (fun j => (scaled_norm (r0 j) (he j 0)).le) fun _ hδ => (scaled_shrink r0 rl cψ he hδ).mono fun _ hj => hj 0

/-- Functionals that fade on the scaled profiles at the points of the support of `g` tend to zero on the smeared profiles. -/
theorem smeared_fade (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0)) (cψ : HasCompactSupport ψ) (he : ∀ j z, Scaled (r j) z ψ (e j z))
    (ce : ∀ j, HasCompactSupport (e j 0)) {ℓ : ℕ → Test → ℂ} {K : Set E4} {s : ℝ} (h : ∀ j, Loc K (ℓ j)) (hK : IsClosed K) {g : Test}
    (hg : HasCompactSupport g) (s0 : 0 < s) (n : Near s (tsupport g) K) (fade : Fade (fun j z => ℓ j (e j z)) (tsupport g)) :
    Tendsto (fun j => ℓ j (conv g (e j 0) hg (ce j))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have I0 : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
  filter_upwards [scaled_shrink r0 rl cψ he s0, fade (ε / (2 * ((∫ z, ‖g z‖) + 1))) (by positivity)] with j hj hf
  have b := Loc.conv_bound hg (ce j) (h j) hK n (hj 0) (fun z hz => by rw [← scaled_tr (he j z) (he j 0)]; exact hf z hz)
  rw [dist_zero_right]
  refine b.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem small_of_van (v : EuclideanVacuum T ω ch) (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0)) (cψ : HasCompactSupport ψ)
    (one : ∫ x, ψ x = 1) (he : ∀ j z, Scaled (r j) z ψ (e j z)) {n : ℕ} (fin : FiniteDimensional ℂ (T.dim n)) {D : ℕ → T.L}
    (hD : ∀ j, D j ∈ T.dim n) (h : Van ω e D) : Small D := by
  have ce (j) : HasCompactSupport (e j 0) := scaled_compact (r0 j) (he j 0) cψ
  have R : Rules T (Sep Set.univ {0}) ω := sepA_eq ▸ v.rules
  let J := {p : Test × Word T.L // SepA (p.1 :: tests p.2)}
  have hg (p : J) : HasCompactSupport p.1.1 := p.2.1 _ (List.mem_cons_self)
  have data (p : J) : ∃ s > 0, IsCompact (cthickening s (tsupport p.1.1)) ∧ (∀ f ∈ tests p.1.2, Off {0} (cthickening s (tsupport p.1.1)) (tsupport f)) ∧
      Sep Set.univ {0} (tests p.1.2) := by
    have q := sepA_iff.1 p.2
    obtain ⟨⟨a, b, c⟩, d⟩ := sep_cons.1 q
    obtain ⟨s, s0, h1, -, h2⟩ := zoneA.room (fun f hf => (d.1 f hf).1) a.isCompact b c
    exact ⟨s, s0, h1, h2, d⟩
  have loc (p : J) (V : T.L) {s : ℝ} (h1 : IsCompact (cthickening s (tsupport p.1.1)))
      (h2 : ∀ f ∈ tests p.1.2, Off {0} (cthickening s (tsupport p.1.1)) (tsupport f)) (h3 : Sep Set.univ {0} (tests p.1.2)) :
      Loc (cthickening s (tsupport p.1.1)) fun f => ω ((V, f) :: p.1.2) := first_loc R h3 h1 (Set.subset_univ _) h2 V
  intro ℓ
  refine small_of_separating (E := T.dim n) (ι := J) (F := fun p j V => ω (((V : T.L), conv p.1.1 (e j 0) (hg p) (ce j)) :: p.1.2))
    (G := fun p V => ω (((V : T.L), p.1.1) :: p.1.2)) (V := fun j => ⟨D j, hD j⟩) (fun p => ?_) (fun p => ?_) (fun p V => ?_) (fun V hV => ?_)
    (fun p => ?_) (ℓ ∘ₗ (T.dim n).subtype)
  · obtain ⟨s, s0, h1, h2, h3⟩ := data p
    filter_upwards [scaled_shrink r0 rl cψ he s0] with j hj
    have sub := conv_support (hg p) (ce j) h1.isClosed (near_cthickening _) (hj 0)
    have L := first_linear R (l := p.1.2) (f := conv p.1.1 (e j 0) (hg p) (ce j))
      (sep_cons.2 ⟨⟨h1.of_isClosed_subset (isClosed_tsupport _) sub, Set.subset_univ _, fun g hg => (h2 g hg).mono sub subset_rfl⟩, h3⟩)
    exact ⟨fun x y => L.map_add x y, fun c x => L.map_smul c x⟩
  · have q := sepA_iff.1 p.2
    have L := first_linear R (l := p.1.2) (f := p.1.1) q
    exact ⟨fun x y => L.map_add x y, fun c x => L.map_smul c x⟩
  · obtain ⟨s, s0, h1, h2, h3⟩ := data p
    exact smeared_limit r0 rl cψ one he ce (loc p V h1 h2 h3) h1.isClosed (hg p) s0 (near_cthickening _)
  · by_contra n0
    have n0 : (V : T.L) ≠ 0 := fun q => n0 (Subtype.ext q)
    obtain ⟨g, l, hs, hn⟩ := v.separating V n0
    exact hn (hV ⟨(g, l), by simpa [tests] using hs⟩)
  · obtain ⟨s, s0, h1, h2, h3⟩ := data p
    have fade := h p.1.2 _ (hg p).isCompact (sepA_iff.2 h3) fun f hf => off_zero.1 ((h2 f hf).mono (self_subset_cthickening _) subset_rfl)
    exact smeared_fade r0 rl cψ he ce (ℓ := fun j f => ω ((D j, f) :: p.1.2)) (fun j => loc p (D j) h1 h2 h3) h1.isClosed (hg p) s0
      (near_cthickening _) fade

end Shell
