import LatticeDag.FieldNodes

/-! `CanonicalSize` gives `FreeLimit` and `SectorFreeLimit` content. If all fields up to some dimension are smaller at short distance than in the
free theory, by a fixed power of the scale, then no `T q` of canonical size makes them of order 1, and the leaves fail. Without
`CanonicalSize` they hold in such a theory if it has few enough null fields (`Checks/Trivial`, `innerLimit_of_bound`). -/

noncomputable section
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap
open MeasureTheory Filter Module LatticeGap GoT GoT.Theory LatticeDag.FieldNodes

namespace LatticeDag.FieldNodes

/-- If a field of dimension `k/2` has at the scale `r q` at most the size `r q ^ (4 - k/2 + δ)`, then the normalized fields tend to 0. -/
theorem CanonicalSize.tendsto_zero {n : ℕ} {r : ℕ → ℝ} {T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n} (c : CanonicalSize r T)
    (r0 : ∀ q, 0 < r q) (r1 : Tendsto r atTop (𝓝 0)) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (B : ℕ → Label →ₗ[ℂ] H)
    {δ : ℝ} (δ0 : 0 < δ) (small : ∀ k ≤ n, ∀ V ∈ Label.dim k, ∃ C : ℝ, ∀ q, ‖B q V‖ ≤ C * r q ^ (4 - (k : ℝ) / 2 + δ))
    (V : Label.dim n) : Tendsto (fun q => B q (T q V)) atTop (𝓝 0) := by
  obtain ⟨A, mem, sum, bd⟩ := c
  simp only [sum, map_sum, map_smul]
  rw [show (0 : H) = ∑ k ∈ Finset.range (n + 1), 0 by simp]
  refine tendsto_finset_sum _ fun k hk => ?_
  have kn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  haveI := labelDim_finite k
  let b := finBasis ℂ (Label.dim k)
  choose l hl using fun j => LinearMap.exists_extend (b.coord j)
  have e (q) : A q k V = ∑ j, l j (A q k V) • (b j : Label) := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨A q k V, mem q k V⟩)
    have h2 (j) : b.repr ⟨A q k V, mem q k V⟩ j = l j (A q k V) := (LinearMap.congr_fun (hl j) ⟨A q k V, mem q k V⟩).symm
    simp only [h2] at h1
    simpa using h1.symm
  choose C hC using fun j => bd (δ / 2) (half_pos δ0) k V (l j)
  choose C' hC' using fun j => small k kn (b j) (b j).2
  have lim : Tendsto (fun q => (∑ j, C j * C' j) * r q ^ (δ / 2)) atTop (𝓝 0) := by
    have := (r1.rpow_const (p := δ / 2) (Or.inr (half_pos δ0).le)).const_mul (∑ j, C j * C' j)
    rwa [Real.zero_rpow (half_pos δ0).ne', mul_zero] at this
  refine squeeze_zero_norm (fun q => ?_) lim
  have R := r0 q
  rw [e q, map_sum, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg R.le _), Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg R.le _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul, norm_smul]
  calc r q ^ ((k : ℝ) / 2 - 4) * (‖l j (A q k V)‖ * ‖B q (b j)‖)
      ≤ r q ^ ((k : ℝ) / 2 - 4) * ((C j * r q ^ (-(δ / 2))) * (C' j * r q ^ (4 - (k : ℝ) / 2 + δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hC j q) (hC' j q) (norm_nonneg _) ((norm_nonneg _).trans (hC j q))) (Real.rpow_nonneg R.le _)
    _ = C j * C' j * (r q ^ ((k : ℝ) / 2 - 4) * r q ^ (-(δ / 2)) * r q ^ (4 - (k : ℝ) / 2 + δ)) := by ring
    _ = C j * C' j * r q ^ (δ / 2) := by rw [← Real.rpow_add R, ← Real.rpow_add R]; congr 2; ring

/-- The condition of `SectorFreeLimit` on one theory `T` and one dimension. -/
def SizedLimit (T : Theory) (read : Label →ₗ[ℂ] T.L) (n : ℕ) : Prop :=
  ∃ (r : ℕ → ℝ) (t : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (m : ℕ) (g : Fin m → Test) (h : ℕ → Fin m → Test) (Γ : Label.dim n → Label.dim n → ℂ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ CanonicalSize r t ∧ (∀ q b x, h q b (r q • x) = g b x) ∧ (∀ q b, ∫ x, h q b x = 0) ∧
    (∀ V W, Tendsto (fun q => ∑ b, ⟪(T.field (read (t q W)) (h q b) T.Ω : T.H), (T.field (read (t q V)) (h q b) T.Ω : T.H)⟫_ℂ)
      atTop (𝓝 (Γ W V))) ∧
    ∀ V, Γ V V = 0 → V.1 ∈ freeNull

theorem sectorFreeLimit_iff (P : Programme) : SectorFreeLimit P ↔ ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T,
    Decomposes D → ∀ᵐ a ∂D.μ, ∀ n, SizedLimit (D.F a).theory (P.limit s).read n := Iff.rfl

/-- **The leaf fails in a theory whose fields are smaller at short distance than canonical, by a power `δ`.** -/
theorem not_sizedLimit {T : Theory} {read : Label →ₗ[ℂ] T.L} {n : ℕ} (hn : ¬ Label.dim n ≤ freeNull) {δ : ℝ} (δ0 : 0 < δ)
    (small : ∀ (r : ℕ → ℝ) (g : Test) (h : ℕ → Test), (∀ q, 0 < r q) → Tendsto r atTop (𝓝 0) → (∀ q x, h q (r q • x) = g x) →
      ∀ k ≤ n, ∀ V ∈ Label.dim k, ∃ C : ℝ, ∀ q, ‖(T.field (read V) (h q) T.Ω : T.H)‖ ≤ C * r q ^ (4 - (k : ℝ) / 2 + δ)) :
    ¬ SizedLimit T read n := by
  rintro ⟨r, t, m, g, h, Γ, r0, r1, c, hs, -, lim, ker⟩
  refine hn fun V hV => ker ⟨V, hV⟩ (tendsto_nhds_unique (lim ⟨V, hV⟩ ⟨V, hV⟩) ?_)
  have z (b : Fin m) := c.tendsto_zero r0 r1
    (fun q => T.U.smooth.subtype ∘ₗ LinearMap.applyₗ T.Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ T.field ∘ₗ read) δ0
    (small r (g b) (fun q => h q b) r0 r1 fun q x => hs q b x) ⟨V, hV⟩
  have := tendsto_finset_sum Finset.univ fun b _ => (z b).inner (𝕜 := ℂ) (z b)
  simpa using this

/-- The same for `FreeLimit`, if its two-point functions are inner products of vectors `A r g q V`, as reflection positivity gives. -/
theorem not_freeLimit {P : Programme} {E : Euclid P} (s : Selection P.R) {n : ℕ} (hn : ¬ Label.dim n ≤ freeNull) {δ : ℝ} (δ0 : 0 < δ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (A : Test → Label →ₗ[ℂ] K)
    (inner : ∀ (h h' : Test), HasCompactSupport h → (∀ x ∈ tsupport h, 0 < x 0) → (∀ x, h' (flip x) = conj (h x)) →
      ∀ V W, s.S 2 ![(E.o s).star W, V] ![h', h] = ⟪A h W, A h V⟫_ℂ)
    (small : ∀ (r : ℕ → ℝ) (g : Test) (h : ℕ → Test), (∀ q, 0 < r q) → Tendsto r atTop (𝓝 0) → (∀ q x, h q (r q • x) = g x) →
      ∀ k ≤ n, ∀ V ∈ Label.dim k, ∃ C : ℝ, ∀ q, ‖A (h q) V‖ ≤ C * r q ^ (4 - (k : ℝ) / 2 + δ)) : ¬ FreeLimit P E := by
  intro fl
  obtain ⟨r, t, m, g, h, h', Γ, r0, r1, c, hg, hh, lim, ker⟩ := fl s n
  refine hn fun V hV => ker ⟨V, hV⟩ (tendsto_nhds_unique (lim ⟨V, hV⟩ ⟨V, hV⟩) ?_)
  have z (b : Fin m) := c.tendsto_zero r0 r1 (fun q => A (h q b)) δ0
    (small r (g b) (fun q => h q b) r0 r1 fun q x => (hh q b x).1) ⟨V, hV⟩
  have e (q) (b : Fin m) (W : Label) : s.S 2 ![(E.o s).star W, W] ![h' q b, h q b] = ⟪A (h q b) W, A (h q b) W⟫_ℂ := by
    refine inner _ _ (scaled_compact (r0 q) (fun x => (hh q b x).1) (hg b).1) (fun x hx => ?_) (fun x => ?_) W W
    · have := (hg b).2 _ (scaled_support (r0 q) (fun x => (hh q b x).1) x hx)
      simpa [r0 q] using this
    · have h1 := hh q b ((r q)⁻¹ • x)
      rw [smul_inv_smul₀ (r0 q).ne'] at h1
      rw [h1.2, h1.1]
  simp only [e]
  have := tendsto_finset_sum Finset.univ fun b _ => (z b).inner (𝕜 := ℂ) (z b)
  simpa using this

end LatticeDag.FieldNodes
