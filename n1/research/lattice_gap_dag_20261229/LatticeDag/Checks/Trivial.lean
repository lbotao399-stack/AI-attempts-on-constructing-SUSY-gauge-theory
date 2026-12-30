import LatticeDag.Root
import LatticeDag.Prescriptions

/-! Some leaves ask for data that can always be chosen, for example the logarithm of an integral. Each theorem here takes one such
leaf and shows what is left of it when the data are chosen in the trivial way. This is no objection to the truth of a leaf. It says what a
proof of the leaf would give, and which clause carries the content. Section 4 is about `FreeLimit` and `SectorFreeLimit` without a clause on
the size of `T q`: they are then statements about the number of null fields only. -/

noncomputable section

open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap
open MeasureTheory Filter Module LatticeGap

namespace LatticeDag.Trivial

/-! ## 1. `Prescriptions`: all `R n` equal -/

section prescriptions
open OneMap
variable {tr : Trajectory}

/-- What the family `R` contributes to `exists_one`: one covariant map with the plus field. -/
structure Single (tr : Trajectory) (Z : ℕ → ℕ → ℝ) (𝓕 : Submodule ℂ Fam) (R' : Renormalization tr) : Prop where
  covariant : Covariant R'
  mem : ∀ V, fam R' V ∈ 𝓕
  plus : ∃ c : ℂ, c ≠ 0 ∧ ∃ V ∈ Label.dim 6, V.1 = c • classicalZero.mkQ Xi.plusRaw ∧ fam R' V - plusFam Z ∈ null tr 𝓕

/-- `𝓕` is stable under the symmetries and contains the plus bilinear. -/
structure Stable (Z : ℕ → ℕ → ℝ) (𝓕 : Submodule ℂ Fam) : Prop where
  plus_mem : plusFam Z ∈ 𝓕
  frefl_mem : ∀ μ, ∀ F ∈ 𝓕, frefl μ F ∈ 𝓕
  fpar_mem : ∀ F ∈ 𝓕, fpar F ∈ 𝓕

/-- The constant family satisfies the leaf. -/
theorem prescriptions_const {Z : ℕ → ℕ → ℝ} {𝓕 : Submodule ℂ Fam} {R' : Renormalization tr} (st : Stable Z 𝓕) (h : Single tr Z 𝓕 R') :
    Prescriptions tr Z (fun _ => R') 𝓕 where
  mem _ := h.mem
  plus_mem := st.plus_mem
  frefl_mem := st.frefl_mem
  fpar_mem := st.fpar_mem
  refl _ _ μ V _ := by rw [h.covariant.refl, sub_self]; exact zero_mem _
  par _ _ V _ := by rw [h.covariant.par, sub_self]; exact zero_mem _
  older _ _ V hV := ⟨V, hV, by rw [sub_self]; exact zero_mem _⟩
  plus := h.plus

/-- **For every `𝓕` the leaf, with `R` free, is the conclusion of `exists_one`.** -/
theorem prescriptions_iff (r : ReflectedIntegral tr) (Z : ℕ → ℕ → ℝ) (𝓕 : Submodule ℂ Fam) :
    (∃ R, Prescriptions tr Z R 𝓕) ↔ Stable Z 𝓕 ∧ ∃ R', Single tr Z 𝓕 R' := by
  constructor
  · rintro ⟨R, p⟩
    obtain ⟨R', o⟩ := exists_one r p
    exact ⟨⟨p.plus_mem, p.frefl_mem, p.fpar_mem⟩, R', o.covariant, o.mem, o.plus⟩
  · rintro ⟨st, R', h⟩
    exact ⟨_, prescriptions_const st h⟩

/-- `𝓕` may be the space of all families, so `mem` and the clauses about stability say nothing either. -/
theorem stable_top (Z : ℕ → ℕ → ℝ) : Stable Z ⊤ := ⟨trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩

/-- `One` with the constant family: `all` holds with the same label. -/
theorem one_const {Z : ℕ → ℕ → ℝ} {𝓕 : Submodule ℂ Fam} {R' : Renormalization tr} (h : Single tr Z 𝓕 R') : One tr Z (fun _ => R') 𝓕 R' :=
  ⟨h.covariant, h.mem, fun _ _ V hV => ⟨V, hV, by rw [sub_self]; exact zero_mem _⟩, h.plus⟩

end prescriptions

/-! ## 2. `Energy.BoxFlux`: with `Choice P.tr` one may take `κ = 0` -/

section flux
open Energy GoT GoT.Theory

/-- The lattice flux of `J̄` around `J` tends to 0. There is no energy in it. -/
def FluxSmall (P : Programme) (n : FieldNodes.Names) : Prop :=
  ∀ (μ : Fin 4) (α α' : Fin 2) (h g : Test), HasCompactSupport g → Plateau h g → ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ‖∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![Xi.partialT ν h, g]‖ ≤ ε

/-- **Under the hypothesis `Choice P.tr` of `final_of_leaves` the leaf is zero flux on the lattice.** -/
theorem boxFlux_iff {P : Programme} (ch : Choice P.tr) (n : FieldNodes.Names) : BoxFlux P n ↔ FluxSmall P n := by
  obtain ⟨e, he, e0⟩ := ch.energy
  constructor
  · rintro ⟨κ, C, hκ, b⟩ μ α α' h g cg pl ε hε
    set A := |C| * ‖tm μ α α' * ∫ x, g x‖ with hA
    have A0 : 0 ≤ A := by positivity
    have small : ∀ᶠ i in atTop, |e i| < ε / 2 / (A + 1) := by
      have := e0.abs
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [b μ α α' h g cg pl (ε / 2) (by positivity), he, ch.ratio, small] with i bi ei ri si
    obtain ⟨r, r0, hr⟩ := ri
    filter_upwards [bi r (e i) r0 hr ei] with N hN
    have k : ‖κ i * e i * tm μ α α' * ∫ x, g x‖ ≤ ε / 2 := by
      have e1 : κ i * e i * tm μ α α' * ∫ x, g x = (e i : ℂ) * (κ i * (tm μ α α' * ∫ x, g x)) := by ring
      rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖κ i‖ * ‖tm μ α α' * ∫ x, g x‖ ≤ A := mul_le_mul_of_nonneg_right ((hκ i).trans (le_abs_self C)) (norm_nonneg _)
      rw [lt_div_iff₀ (by positivity)] at si
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (e i)), abs_nonneg (e i)]
    calc _ = ‖(∑ ν, P.R.corr i N ![n.Jb ν α', n.J μ α] ![Xi.partialT ν h, g] - κ i * e i * tm μ α α' * ∫ x, g x) +
          κ i * e i * tm μ α α' * ∫ x, g x‖ := by rw [sub_add_cancel]
      _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add hN k)
      _ = ε := by ring
  · intro b
    refine ⟨fun _ => 0, 0, by simp, fun μ α α' h g cg pl ε hε => ?_⟩
    filter_upwards [b μ α α' h g cg pl ε hε] with i hi r e _ _ _
    simpa using hi

end flux

/-! ## 3. `Energy.BoxLimits.vacuum`: `w` is the logarithm of the vacuum integral and `H = 0` -/

section boxes
open Energy BoundsSplit

/-- The boxes with this choice. -/
def trivialBoxes {fam : CouplingFamily} (B : Boxes fam) : Boxes fam :=
  { B with
    H := fun _ _ => 0
    w := fun δ i N => Real.log ‖vac (massless (fam.tr δ)) i N‖ }

/-- The clause `vacuum` holds for every family of couplings. -/
theorem vacuum_trivial {fam : CouplingFamily} (B : Boxes fam) (v : ∀ δ i N, vac (massless (fam.tr δ)) i N ≠ 0) (i : ℕ) :
    ∀ᵐ δ ∂volume.restrict fam.I,
      Tendsto (fun N => Real.exp (-(trivialBoxes B).w δ i ((trivialBoxes B).c N)) * ‖vac (massless (fam.tr δ)) i ((trivialBoxes B).c N)‖) atTop
        (𝓝 (Real.exp (-((fam.tr δ).side i ^ 4 * (trivialBoxes B).H i δ)))) := by
  refine ae_of_all _ fun δ => ?_
  have e : ∀ N, Real.exp (-(trivialBoxes B).w δ i ((trivialBoxes B).c N)) * ‖vac (massless (fam.tr δ)) i ((trivialBoxes B).c N)‖ = 1 := fun N => by
    have p : 0 < ‖vac (massless (fam.tr δ)) i ((trivialBoxes B).c N)‖ := norm_pos_iff.2 (v δ i _)
    simp only [trivialBoxes] at p ⊢
    rw [Real.exp_neg, Real.exp_log p, inv_mul_cancel₀ p.ne']
  simp only [e]
  simp [trivialBoxes]

/-- With this choice large deficits do not occur: `meas` and `rare` hold. -/
theorem rare_trivial {fam : CouplingFamily} (B : Boxes fam) :
    (∀ i, AEMeasurable ((trivialBoxes B).H i) (volume.restrict fam.I)) ∧
    ∃ θ > 0, ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ i, ∫⁻ δ in fam.I, ENNReal.ofReal (Real.exp (θ * (trivialBoxes B).H i δ)) ≤ C := by
  refine ⟨fun i => aemeasurable_const, 1, one_pos, volume fam.I, ?_, fun i => ?_⟩
  · exact isCompact_Icc.measure_lt_top.ne
  · simp [trivialBoxes]

/-- The other leaves for this choice: the energy density is bounded, and its negative part tends to 0 for all couplings. -/
theorem sign_trivial {fam : CouplingFamily} (B : Boxes fam) :
    EnergySign (trivialBoxes B) ↔ ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ δ ∂volume.restrict fam.I, -B.e i δ ≤ ε := by
  constructor
  · intro h ε hε
    filter_upwards [h 0 ε hε] with i hi
    filter_upwards [hi] with δ hδ using hδ le_rfl
  · intro h K ε hε
    filter_upwards [h ε hε] with i hi
    filter_upwards [hi] with δ hδ _ using hδ

end boxes

/-! ## 4. `FreeLimit` and `SectorFreeLimit`: `T q` can be an orthonormalization -/

section gram

/-- Any forms of vectors, at any scales, with one common kernel `K` can be normalized to a constant form. Its kernel lies in any `N` that
is at least as large as `K`. So the existence of normalizations with a limit says only `dim K ≤ dim N`. -/
theorem exists_normalization {D H : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (A : ℕ → Fin m → D →ₗ[ℂ] H) (K N : Submodule ℂ D) (hK : ∀ q V, (∀ a, A q a V = 0) ↔ V ∈ K) (h : finrank ℂ K ≤ finrank ℂ N) :
    ∃ (T : ℕ → D →ₗ[ℂ] D) (Γ : D → D → ℂ), (∀ q V W, ∑ a, ⟪A q a (T q W), A q a (T q V)⟫_ℂ = Γ W V) ∧ ∀ V, Γ V V = 0 → V ∈ N := by
  classical
  let B (q : ℕ) : D →ₗ[ℂ] PiLp 2 fun _ : Fin m => H := (WithLp.linearEquiv 2 ℂ (Fin m → H)).symm.toLinearMap ∘ₗ LinearMap.pi (A q)
  have hB (q) (V) (a) : B q V a = A q a V := rfl
  have ker (q) : LinearMap.ker (B q) = K := by
    ext V
    rw [LinearMap.mem_ker, ← hK q V]
    exact ⟨fun h a => by rw [← hB, h]; rfl, fun h => by ext a; rw [hB, h]; rfl⟩
  let d := finrank ℂ D - finrank ℂ K
  have rk (q) : finrank ℂ (LinearMap.range (B q)) = d := by
    have := (B q).finrank_range_add_finrank_ker
    rw [ker q] at this
    omega
  let b (q) : OrthonormalBasis (Fin d) ℂ (LinearMap.range (B q)) := (stdOrthonormalBasis ℂ _).reindex (finCongr (rk q))
  have pre (q) (j : Fin d) : ∃ V, B q V = b q j := (b q j).2
  choose p hp using pre
  let ι (q) : (Fin d → ℂ) →ₗ[ℂ] D := Fintype.linearCombination ℂ (p q)
  have hι (q) (c) : B q (ι q c) = ((∑ j, c j • b q j : LinearMap.range (B q)) : PiLp 2 fun _ : Fin m => H) := by
    simp [ι, Fintype.linearCombination_apply, hp]
  -- coordinates on `D` with kernel in `N`
  obtain ⟨L, hL⟩ : ∃ L : D →ₗ[ℂ] (Fin d → ℂ), LinearMap.ker L ≤ N := by
    have hq : finrank ℂ (D ⧸ N) ≤ d := by
      have := N.finrank_quotient_add_finrank
      omega
    let f : (D ⧸ N) →ₗ[ℂ] (Fin d → ℂ) := Function.ExtendByZero.linearMap ℂ (Fin.castLE hq) ∘ₗ (finBasis ℂ (D ⧸ N)).equivFun.toLinearMap
    have hf : Function.Injective f :=
      (Function.extend_injective (Fin.castLE_injective hq) (0 : Fin d → ℂ)).comp (finBasis ℂ (D ⧸ N)).equivFun.injective
    exact ⟨f ∘ₗ N.mkQ, by rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hf]; exact (Submodule.ker_mkQ N).le⟩
  refine ⟨fun q => ι q ∘ₗ L, fun W V => ∑ j, conj (L W j) * L V j, fun q V W => ?_, fun V hV => hL ?_⟩
  · have e : ∑ a, ⟪A q a (ι q (L W)), A q a (ι q (L V))⟫_ℂ = ⟪B q (ι q (L W)), B q (ι q (L V))⟫_ℂ := by
      rw [PiLp.inner_apply]; rfl
    simp only [LinearMap.comp_apply]
    rw [e, hι, hι, ← Submodule.coe_inner, (b q).orthonormal.inner_sum]
  · have z : ∀ j, L V j = 0 := by
      have e : ∑ j, conj (L V j) * L V j = ((∑ j, ‖L V j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun j _ => Complex.conj_mul' _
      change ∑ j, conj (L V j) * L V j = 0 at hV
      rw [e, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at hV
      exact fun j => by simpa using hV j (Finset.mem_univ j)
    exact funext z

open GoT LatticeDag.FieldNodes

/-- The condition of `SectorFreeLimit` on one theory `T` and one dimension, without a clause on the size of `t q`. -/
def InnerLimit (T : Theory) (read : Label →ₗ[ℂ] T.L) (n : ℕ) : Prop :=
  ∃ (r : ℕ → ℝ) (t : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (m : ℕ) (g : Fin m → Test) (h : ℕ → Fin m → Test) (Γ : Label.dim n → Label.dim n → ℂ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ q b x, h q b (r q • x) = g b x) ∧ (∀ q b, ∫ x, h q b x = 0) ∧
    (∀ V W, Tendsto (fun q => ∑ b, ⟪(T.field (read (t q W)) (h q b) T.Ω : T.H), (T.field (read (t q V)) (h q b) T.Ω : T.H)⟫_ℂ)
      atTop (𝓝 (Γ W V))) ∧
    ∀ V, Γ V V = 0 → V.1 ∈ freeNull

/-- The same for `FreeLimit`, for one selection. -/
def EuclidLimit (P : Programme) (E : Euclid P) (s : Selection P.R) (n : ℕ) : Prop :=
  ∃ (r : ℕ → ℝ) (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (m : ℕ) (g : Fin m → Test) (h h' : ℕ → Fin m → Test)
    (Γ : Label.dim n → Label.dim n → ℂ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ a, HasCompactSupport (g a) ∧ ∀ x ∈ tsupport (g a), 0 < x 0) ∧
    (∀ q a x, h q a (r q • x) = g a x ∧ h' q a (flip (r q • x)) = conj (g a x)) ∧
    (∀ V W, Tendsto (fun q => ∑ a, s.S 2 ![(E.o s).star (T q W), (T q V : Label)] ![h' q a, h q a]) atTop (𝓝 (Γ W V))) ∧
    ∀ V, Γ V V = 0 → V.1 ∈ freeNull

/-- Finitely many test functions, scaled to 0, see every field up to dimension `n / 2` that is not in `K`. This says nothing about the size of the
values, and nothing about a free theory. -/
def Seen (T : Theory) (read : Label →ₗ[ℂ] T.L) (n : ℕ) (K : Submodule ℂ Label) : Prop :=
  ∃ (r : ℕ → ℝ) (m : ℕ) (g : Fin m → Test) (h : ℕ → Fin m → Test),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ q b x, h q b (r q • x) = g b x) ∧ (∀ q b, ∫ x, h q b x = 0) ∧
    ∀ q, ∀ V : Label.dim n, (∀ b, T.field (read V) (h q b) T.Ω = 0) ↔ V.1 ∈ K

/-- **The bound of the number of null fields, for which `SectorFreeLimit` is used, gives `InnerLimit` back.** -/
theorem innerLimit_of_bound {T : Theory} {read : Label →ₗ[ℂ] T.L} {n : ℕ} {K : Submodule ℂ Label} (s : Seen T read n K)
    (b : finrank ℂ ↥(K ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n)) : InnerLimit T read n := by
  haveI := labelDim_finite n
  obtain ⟨r, m, g, h, r0, r1, hs, hi, hK⟩ := s
  rw [← finrank_comap_subtype, ← finrank_comap_subtype] at b
  obtain ⟨t, Γ, h1, h2⟩ := exists_normalization
    (fun q b => T.U.smooth.subtype ∘ₗ LinearMap.applyₗ T.Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ T.field ∘ₗ read ∘ₗ (Label.dim n).subtype)
    (K.comap (Label.dim n).subtype) (freeNull.comap (Label.dim n).subtype)
    (fun q V => by simpa using hK q V) b
  refine ⟨r, t, m, g, h, Γ, r0, r1, hs, hi, fun V W => ?_, h2⟩
  have e : ∀ q, ∑ b, ⟪(T.field (read (t q W)) (h q b) T.Ω : T.H), (T.field (read (t q V)) (h q b) T.Ω : T.H)⟫_ℂ = Γ W V := fun q => by
    rw [← h1 q V W]; rfl
  simp only [e]
  exact tendsto_const_nhds

/-- The same for `FreeLimit`: if the two-point functions at the scales are inner products of vectors `A q a V` and these see every field that is
not null, then the bound of `NullFields` gives `EuclidLimit` back. -/
theorem freeLimit_of_bound {P : Programme} {E : Euclid P}
    (seen : ∀ (s : Selection P.R) (n : ℕ), ∃ (r : ℕ → ℝ) (m : ℕ) (g : Fin m → Test) (h h' : ℕ → Fin m → Test)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (A : ℕ → Fin m → Label.dim n →ₗ[ℂ] K),
      (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ a, HasCompactSupport (g a) ∧ ∀ x ∈ tsupport (g a), 0 < x 0) ∧
      (∀ q a x, h q a (r q • x) = g a x ∧ h' q a (flip (r q • x)) = conj (g a x)) ∧
      (∀ q a (V W : Label.dim n), s.S 2 ![(E.o s).star W, (V : Label)] ![h' q a, h q a] = ⟪A q a W, A q a V⟫_ℂ) ∧
      ∀ q V, (∀ a, A q a V = 0) ↔ V.1 ∈ null (E.G s))
    (b : ∀ s n, finrank ℂ ↥(null (E.G s) ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n)) :
    ∀ s n, EuclidLimit P E s n := by
  intro s n
  haveI := labelDim_finite n
  obtain ⟨r, m, g, h, h', K, _, _, A, r0, r1, hg, hh, hS, hK⟩ := seen s n
  have bn := b s n
  rw [← finrank_comap_subtype, ← finrank_comap_subtype] at bn
  obtain ⟨t, Γ, h1, h2⟩ := exists_normalization A ((null (E.G s)).comap (Label.dim n).subtype) (freeNull.comap (Label.dim n).subtype)
    (fun q V => by simpa using hK q V) bn
  refine ⟨r, t, m, g, h, h', Γ, r0, r1, hg, hh, fun V W => ?_, h2⟩
  simp only [hS, h1]
  exact tendsto_const_nhds

end gram

/-! ## 5. `HasNames`: names exist for every theory whose fields come from the lattice -/

open FieldNodes in
theorem exists_names {M : Mixture} (h : Function.Surjective M.read) : ∃ n, HasNames n M := by
  obtain ⟨j, hj⟩ := M.read.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)
  have e : ∀ x, M.read (j x) = x := fun x => LinearMap.congr_fun hj x
  exact ⟨⟨j M.T.φ, j M.T.φb, fun μ => j (M.T.R μ), fun μ α => j (M.T.J μ α), fun μ α => j (M.T.Jb μ α), fun μ ν => j (M.T.Θ μ ν),
    fun α => j ∘ₗ M.T.δ α ∘ₗ M.read, fun α => j ∘ₗ M.T.δb α ∘ₗ M.read⟩,
    ⟨e _, e _, fun _ => e _, fun _ _ => e _, fun _ _ => e _, fun _ _ => e _, fun _ _ => e _, fun _ _ => e _⟩⟩

end LatticeDag.Trivial
