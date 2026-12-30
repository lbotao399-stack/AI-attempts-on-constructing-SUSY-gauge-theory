import Shell.Setting

/-! # A small sphere of current around a field

`Probe` holds a cutoff `F₀` that is one near the support of `ψ`, the scaled profiles and the coefficients of the expansions of `J_μ` and `V`.
`cut S j z` is `F₀((· - z)/r_j)`. The flux of `J` through it around `V` at `z` is, up to a fading error, the word with the coefficient
`total S j = Σ_μ r_j³ D_μ j` (`flux_fade`). -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum)
open LatticeDag.Xi (Small Radial)

namespace Shell

variable {T : Theory}

structure Probe (T : Theory) (r : ℕ → ℝ) (F₀ ψ : Test) (O₀ : Set E4) (k e : ℕ → E4 → Test) (h : Fin 4 → ℕ → E4 → Test) : Prop where
  r0 : ∀ j, 0 < r j
  rl : Tendsto r atTop (𝓝 0)
  cF : HasCompactSupport F₀
  cψ : HasCompactSupport ψ
  one : ∫ x, ψ x = 1
  isOpen : IsOpen O₀
  sub : tsupport ψ ⊆ O₀
  F1 : ∀ x ∈ O₀, F₀ x = 1
  sk : ∀ j z, Scaled (r j) z F₀ (k j z)
  se : ∀ j z, Scaled (r j) z ψ (e j z)
  sh : ∀ μ j z, Scaled (r j) z (partialT μ F₀) (h μ j z)

/-- `F₀((y - z)/r)`. -/
def cut (r : ℕ → ℝ) (k : ℕ → E4 → Test) (j : ℕ) (z : E4) : Test := ((r j ^ 4 : ℝ) : ℂ) • k j z

/-- The coefficient of the whole sphere. -/
def total (r : ℕ → ℝ) (D : Fin 4 → ℕ → T.L) (j : ℕ) : T.L := ∑ μ, ((r j ^ 3 : ℝ) : ℂ) • D μ j

theorem tsupport_smul (c : ℂ) (f : Test) : tsupport (c • f : Test) ⊆ tsupport f :=
  (suppIn (tsupport f) (isClosed_tsupport f)).smul_mem c (x := f) (show tsupport f ⊆ tsupport f from subset_rfl)

variable {r : ℕ → ℝ} {F₀ ψ : Test} {O₀ : Set E4} {k e : ℕ → E4 → Test} {h : Fin 4 → ℕ → E4 → Test}

namespace Probe

variable (S : Probe T r F₀ ψ O₀ k e h)
include S

theorem cut_eq (j : ℕ) (z : E4) : cutoff F₀ (r j) z (cut r k j z) := fun y => by
  change ((r j ^ 4 : ℝ) : ℂ) * k j z y = _
  rw [S.sk, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast (pow_pos (S.r0 j) 4).ne'), one_mul]

theorem partial_cut (μ : Fin 4) (j : ℕ) (z : E4) : partialT μ (cut r k j z) = ((r j ^ 3 : ℝ) : ℂ) • h μ j z :=
  partial_cutoff (S.r0 j) (S.cut_eq j z) μ (S.sh μ j z)

/-- The cutoff is one near the scaled profile. -/
theorem cut_one (j : ℕ) (z : E4) : ∃ O, IsOpen O ∧ tsupport (e j z) ⊆ O ∧ ∀ x ∈ O, cut r k j z x = 1 := by
  refine ⟨(fun x : E4 => (r j)⁻¹ • (x - z)) ⁻¹' O₀, S.isOpen.preimage (by fun_prop), fun x hx => ?_, fun x hx => ?_⟩
  · have : tsupport (e j z) ⊆ (fun x : E4 => (r j)⁻¹ • (x - z)) ⁻¹' tsupport ψ :=
      closure_minimal (fun y hy => subset_tsupport _ (by
        rw [Function.mem_support, S.se] at hy
        exact right_ne_zero_of_mul hy)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact S.sub (this hx)
  · rw [S.cut_eq]; exact S.F1 _ hx

theorem apart (μ : Fin 4) : Disjoint (tsupport (partialT μ F₀)) (tsupport ψ) := (LatticeDag.Xi.partial_away S.isOpen S.F1).mono_right S.sub

theorem compact (μ : Fin 4) : HasCompactSupport (partialT μ F₀) := LatticeDag.Xi.partial_compact S.cF

theorem cut_compact (j : ℕ) (z : E4) : HasCompactSupport (cut r k j z) :=
  (scaled_compact (S.r0 j) (S.sk j z) S.cF).isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul _ _)

/-- **The flux through a small sphere is one coefficient.** `N` are the numbers of the expansion. -/
theorem flux_fade {Q Z : Set E4} (zn : Zone Q Z) {ρ : Word T.L → ℂ} (R : Rules T (Sep Q Z) ρ) {J : Fin 4 → T.L} {V : T.L} {D : Fin 4 → ℕ → T.L}
    {N : Fin 4 → ℕ → E4 → ℂ} {l : Word T.L} (hl : Sep Q Z (tests l)) {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ Q)
    (hd : ∀ f ∈ tests l, Off Z K (tsupport f)) {a : ℝ} (ha : 0 < 3 + a) (N0 : ∀ j z, ∑ μ, ((r j ^ 3 : ℝ) : ℂ) * N μ j z = 0)
    (ex : ∀ μ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖ρ ((J μ, h μ j z) :: (V, e j z) :: l) - N μ j z * ρ l - ρ ((D μ j, e j z) :: l)‖ ≤ C * r j ^ a) :
    Fade (fun j z => ∑ μ, ρ ((J μ, partialT μ (cut r k j z)) :: (V, e j z) :: l) - ρ ((total r D j, e j z) :: l)) K := by
  have E : Fade (fun j z => ∑ μ, ((r j ^ 3 : ℝ) : ℂ) * (ρ ((J μ, h μ j z) :: (V, e j z) :: l) - N μ j z * ρ l - ρ ((D μ j, e j z) :: l))) K := by
    refine Fade.sum _ fun μ _ => ?_
    obtain ⟨C, hC⟩ := ex μ
    refine Fade.of_rate S.rl (C := C) ha (hC.mono fun j hj z hz => ?_)
    have r3 : 0 ≤ r j ^ 3 := (pow_pos (S.r0 j) 3).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r3]
    refine (mul_le_mul_of_nonneg_left (hj z hz) r3).trans (le_of_eq ?_)
    rw [Real.rpow_add (S.r0 j), show r j ^ (3 : ℝ) = r j ^ 3 by exact_mod_cast Real.rpow_natCast (r j) 3]
    ring
  refine E.congr ?_
  have P (μ : Fin 4) := eventually_pair zn S.r0 S.rl hl hK hQ hd (S.compact μ) S.cψ (S.apart μ) (S.sh μ) S.se
  filter_upwards [eventually_all.2 P, eventually_beside zn S.r0 S.rl hl hK hQ hd S.cψ S.se] with j p q z hz
  have e1 : ρ ((total r D j, e j z) :: l) = ∑ μ, ((r j ^ 3 : ℝ) : ℂ) * ρ ((D μ j, e j z) :: l) := by
    change (first_linear R (l := l) (f := e j z) (q z hz)).mk' _ (total r D j) = _
    rw [total, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul]; rfl
  have e2 (μ : Fin 4) : ρ ((J μ, partialT μ (cut r k j z)) :: (V, e j z) :: l) = ((r j ^ 3 : ℝ) : ℂ) * ρ ((J μ, h μ j z) :: (V, e j z) :: l) := by
    rw [S.partial_cut]; exact first_smul R _ (p μ z hz)
  have e3 : (∑ μ, ((r j ^ 3 : ℝ) : ℂ) * (N μ j z * ρ l)) = 0 := by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, N0, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e1, e3, sub_zero, Finset.sum_congr rfl fun μ _ => e2 μ]

/-- **In the vacuum the coefficient tends to the variation of the field.** -/
theorem total_limit {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L} (v : EuclideanVacuum T ω ch) {J : Fin 4 → T.L} {δ : Module.End ℂ T.L}
    (fl : LatticeGap.Xi.Flux T ω J δ) {V : T.L} {D : Fin 4 → ℕ → T.L} {a : ℝ} (ha : 0 < 3 + a) {n : ℕ} (fin : FiniteDimensional ℂ (T.dim n))
    (hD : ∀ μ j, D μ j ∈ T.dim n) (hV : δ V ∈ T.dim n)
    (ex : ∀ μ (l : Word T.L) (K : Set E4), IsCompact K → SepA (tests l) → (∀ f ∈ tests l, Disjoint K (tsupport f)) →
      ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ‖ω ((J μ, h μ j z) :: (V, e j z) :: l) - ω [(J μ, h μ j z), (V, e j z)] * ω l - ω ((D μ j, e j z) :: l)‖ ≤ C * r j ^ a) :
    (∀ j z, ∑ μ, ((r j ^ 3 : ℝ) : ℂ) * ω [(J μ, h μ j z), (V, e j z)] = 0) ∧ Small fun j => total r D j - δ V := by
  have R : Rules T (Sep Set.univ {0}) ω := sepA_eq ▸ v.rules
  have ce (j z) : HasCompactSupport (e j z) := scaled_compact (S.r0 j) (S.se j z) S.cψ
  have N0 (j z) : ∑ μ, ((r j ^ 3 : ℝ) : ℂ) * ω [(J μ, h μ j z), (V, e j z)] = 0 := by
    have w := fl.ward V (e j z) (cut r k j z) [] (by simpa [SepA, tests] using ce j z) (S.cut_compact j z) (S.cut_one j z) (by simp [tests])
    rw [v.centered _ _ (ce j z)] at w
    rw [← w]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [S.partial_cut]
    refine (first_smul R _ (sepA_iff.1 ?_)).symm
    exact sepA_two.2 ⟨scaled_compact (S.r0 j) (S.sh μ j z) (S.compact μ), ce j z, scaled_disjoint (S.sh μ j z) (S.se j z) (S.apart μ)⟩
  refine ⟨N0, small_of_van v S.r0 S.rl S.cψ S.one S.se fin (fun j => (T.dim n).sub_mem ?_ hV) fun l K hK hl hd => ?_⟩
  · exact (T.dim n).sum_mem fun μ _ => (T.dim n).smul_mem _ (hD μ j)
  have hd' := fun f hf => off_zero.2 (hd f hf)
  have hl' := sepA_iff.1 hl
  refine ((S.flux_fade zoneA R hl' hK (Set.subset_univ _) hd' ha N0 fun μ => ex μ l K hK hl hd).neg).congr ?_
  filter_upwards [eventually_beside zoneA S.r0 S.rl hl' hK (Set.subset_univ _) hd' S.cψ S.se,
    eventually_beside zoneA S.r0 S.rl hl' hK (Set.subset_univ _) hd' S.cF S.sk] with j p q z hz
  have w := fl.ward V (e j z) (cut r k j z) l (sepA_iff.2 (p z hz)) (S.cut_compact j z) (S.cut_one j z) fun f hf =>
    (off_zero.1 ((sep_cons.1 (q z hz)).1.2.2 f hf)).mono_left (tsupport_smul _ _)
  rw [w, (first_linear R (p z hz)).map_sub, neg_sub]

end Probe

end Shell
