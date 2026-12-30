import LatticeDag.Ring

/-!
# Fields at short distance

`OA` is `n1/research/overlap_adjoint_20261205`. Dimensions are counted in halves.

* `Free`: the free vector multiplet in coordinates (data, one object for all programmes).
* `Frame`: the maps `I_q⁻¹` of the notes for a sequence of interior levels, on the fields of the limit theory.
* `Frame.Free3`: these maps carry rotations and dotted charges to the free ones, [OA Symmetry, Theorem 3].
* `Frame.Sizes`: the size of `I_q⁻¹V`, [OA Chiral ring relation (5)] = [OA Curl identity (7)].
* `Frame.Shell`: the shell around a closed field, [OA Chiral ring relation, Lemma 3].
* `ShortDistanceFrame` (core): the three together.
* `FreeFacts` (routine): finite facts about the free polynomials.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag.Ring

namespace LatticeDag.RingSplit

/-- **Data.** The concrete object is `freeM` in `FreeModel.lean`. The free vector multiplet of [OA Schedule symmetry (6)] in coordinates: `X N` is the space
of the invariant polynomials of dimension at most `N/2` in the jets of `λ, λ̄, F, F̄` modulo the free equations (`𝒱/𝒩⁰`), `rot` the
natural rotations, `δb` the derivations `Q̄⁰`, `inc` the inclusion of the smaller space, and `br g` the vector `v⁰_g(E⁰, V⁰)` of [OA Chiral ring relation, Lemma 1]: the part of dimension
at most `n/2` in the expansion of the free shell with the polynomial `g(z₁, z₂)`. -/
structure Free where
  d : ℕ → ℕ
  rot : ∀ N, SL2 × SL2 → Module.End ℂ (EuclideanSpace ℂ (Fin (d N)))
  δb : ∀ N, Fin 2 → EuclideanSpace ℂ (Fin (d N)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d (N + 1)))
  inc : ∀ N, EuclideanSpace ℂ (Fin (d N)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d (N + 1)))
  br : MvPolynomial (Fin 2) ℂ → ∀ a b n, EuclideanSpace ℂ (Fin (d a)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d b)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d n))

abbrev Free.X (M : Free) (N : ℕ) : Type := EuclideanSpace ℂ (Fin (M.d N))

/-- The maps `J N i = I_q⁻¹` at the interior levels `q = q_i`, the numbers `c i = e^{iϑ_q} a_q^{1/2}` and the ratios `r i = a_0/a_q`.
`step`: it is one map for all dimensions. In the notes `I_q` is defined by the fields, `O(I_qV;f) = O^{[q]}(E_qV;f)`, and `E_q` is made for each dimension by itself
[OA `overlap_schedule_symmetry_dec26.md`, Theorem 3, and l. 701-702; `overlap_schedule_short_distance_dec26.md` (8)]. Without `step` a frame could exchange two fields of
different dimension with the same rotations, and the proof of `ScalarStep` would fail. At a level `i` the notes have `I_q` only for the dimensions up to some bound that grows with `i`;
above it `J` is any extension. -/
structure Frame (M : Free) (T : Theory) where
  J : ∀ N, ℕ → T.dim N ≃ₗ[ℂ] M.X N
  c : ℕ → ℂ
  r : ℕ → ℝ
  step : ∀ N i (V : T.dim N) (V' : T.dim (N + 1)), (V' : T.L) = V → J (N + 1) i V' = M.inc N (J N i V)

variable {M : Free} {T : Theory}

/-- The fields `u i`, in the free coordinates at the levels `σ i`, converge to `v`. -/
def Frame.To (F : Frame M T) (N : ℕ) (σ : ℕ → ℕ) (u : ℕ → T.L) (v : M.X N) : Prop :=
  ∃ u' : ℕ → T.dim N, (∀ i, (u' i : T.L) = u i) ∧ Tendsto (fun i => F.J N (σ i) (u' i)) atTop (𝓝 v)

/-- [OA Schedule symmetry, Theorem 3]. The convergence of the matrices is stated on convergent sequences of vectors, which is the same
in finite dimension. For (a) the group is used in place of its generators. -/
structure Frame.Free3 (F : Frame M T) : Prop where
  c_ne : ∀ i, F.c i ≠ 0
  rot : ∀ g N σ u v, Tendsto σ atTop atTop → F.To N σ u v → F.To N σ (fun i => T.rot g (u i)) (M.rot N g v)
  δb : ∀ α N σ u v, Tendsto σ atTop atTop → F.To N σ u v → F.To (N + 1) σ (fun i => F.c (σ i) • T.δb α (u i)) (M.δb N α v)
  same : ∀ N, ∃ e : T.dim N ≃ₗ[ℂ] M.X N, ∀ g (V W : T.dim N), (W : T.L) = T.rot g V → e W = M.rot N g (e V)

/-- [OA Chiral ring relation (5)], `ε = 1/100`. The second clause is the bound for the components of the top dimension `w + |β| = (N+1)/2`;
these are the functionals that vanish on `dim N`. -/
structure Frame.Sizes (F : Frame M T) : Prop where
  r_pos : ∀ i, 1 ≤ F.r i
  top : Tendsto F.r atTop atTop
  up : ∀ N (V : T.dim N), ∃ C : ℝ, ∀ i, ‖F.J N i V‖ ≤ C * F.r i ^ ((N : ℝ) / 2 - 4 + 2 / 100)
  down : ∀ N (ℓ : T.L →ₗ[ℂ] ℂ), (∀ V ∈ T.dim N, ℓ V = 0) → ∃ C : ℝ, ∀ i (u : M.X (N + 1)),
    ‖ℓ ((F.J (N + 1) i).symm u)‖ ≤ C * F.r i ^ (4 - ((N : ℝ) + 1) / 2 + 2 / 100) * ‖u‖

/-- [OA Chiral ring relation, Lemma 3] for `E = Q̄_- S`, with `(n+1)/2 = w_*`. `S` has a parity. The sequences `k i • E` and `V i` converge in the free coordinates.
Then the bracket of the limits is a limit of variations.
The note states this along a subsequence on which the subspaces of the variations converge; here it is asked along the whole sequence `σ`. This follows, though the
note does not write it: the dimension of the subspaces is fixed, so every subsequence has a further one on which they converge, and then the bracket lies in the limit.
Hence the distance of the bracket to the subspaces goes to 0 along `σ`. -/
def Frame.Shell (F : Frame M T) : Prop :=
  ∀ (m a b n : ℕ), n + 1 + 5 + 2 * m = a + 1 + b → ∀ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous m →
    ∀ S ∈ T.dim a, (∃ p : ℂ, T.rot (-1, -1) S = p • S) → T.δb 0 S ≠ 0 →
    (∃ C : ℝ, ∀ i (S' : T.dim a) (E' : T.dim (a + 1)), (S' : T.L) = S → (E' : T.L) = T.δb 0 S →
      ‖F.J a i S'‖ ≤ C * F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) * ‖F.J (a + 1) i E'‖) →
    ∀ (σ : ℕ → ℕ) (k : ℕ → ℂ) (V : ℕ → T.L) (E₀ : M.X (a + 1)) (V₀ : M.X b), Tendsto σ atTop atTop → (∀ i, T.δb 0 (V i) = 0) →
      F.To (a + 1) σ (fun i => k i • T.δb 0 S) E₀ → F.To b σ V V₀ →
      ∃ B : ℕ → T.L, (∀ i, B i ∈ T.dim n) ∧ F.To (n + 1) σ (fun i => T.δb 0 (B i)) (M.br g (a + 1) b (n + 1) E₀ V₀)

/-- **Leaf, core.** For each limit theory there is a frame with
(1) [OA `overlap_schedule_symmetry_dec26.md`, lines 147-157, Theorem 3]: "(a) `I_q⁻¹Σ_{ρσ}I_q → Σ⁰_{ρσ}`. (b) If `e=0`, there are phases with
`e^{-iϑ_q}a_q^{1/2}I_q⁻¹Q_αI_q → Q⁰_α` and `e^{iϑ_q}a_q^{1/2}I_q⁻¹Q̄_α̇I_q → Q̄⁰_α̇`. (c) If `e=0`, the representation `D` on `𝒬_w̄` is equivalent to the natural one on
the invariant polynomials `𝒱_w̄/𝒩⁰` of the free theory.";
(2) [OA `overlap_chiral_ring_relation_dec27.md`, lines 93-95, (5)]: "`|V̂| ≤ M^{w̄-4+2ε}|V| (V∈𝒬_w̄)`, `|(I_qu)_{w,β}| ≤ M^{4-w-|β|+2ε}|u|`";
(3) [OA `overlap_chiral_ring_relation_dec27.md`, lines 163-172, Lemma 3]: "Let `E=qT≠0` with fixed `T∈𝒬_{w̄_E-1/2}`, and let `|T̂| ≤ C M^{-1/2+4ε}|Ê|`. Let `V_q∈𝒬_{w̄_V}` with
`qV_q=0`. Let a subsequence of the interior levels be such that `Ê/|Ê|→E⁰`, `V̂_q/|V̂_q|→V⁰`, and the subspaces `I_q⁻¹q𝒬_{w_*-1/2}` of `𝒱_{w_*}/𝒩⁰` converge to a subspace
`𝓑_∞(w_*)`. Then `v⁰_g(E⁰,V⁰)∈𝓑_∞(w_*)`."
Physics input: the uniform estimates of the renormalization group; for (3) the expansion of two thin fields through a given order
([OA Schedule expansion, Theorem 2]) and the Ward identity; and the field equations in the limit [OA Schedule field equations, Theorem 1 (15)], from which the note proves (1).
A proof of this leaf must not use `LatticeOpen.equations_of_frame`, which goes the other way. The premise `LabelRotations` is proved elsewhere (`P.LorentzRestored`); it says that
`rot` is the complex-linear extension of the notes' `D`, so `Free3.rot` and `Free3.same` ask only for what Theorem 3 (a), (c) says. -/
def ShortDistanceFrame (M : Free) (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T → ∃ F : Frame M (P.limit s).T, F.Free3 ∧ F.Sizes ∧ F.Shell

/-- Left scalar of right weight `n/2` in the free multiplet. -/
def Free.LS (M : Free) (N n : ℕ) (v : M.X N) : Prop :=
  (∀ A, M.rot N (A, 1) v = v) ∧ ∀ z : ℂˣ, M.rot N (1, Sl2.dg z) v = (z : ℂ) ^ n • v

def Free.High (M : Free) (N : ℕ) (v : M.X N) : Prop := ∀ t, M.rot N (1, Sl2.up t) v = v

/-- **Leaf, routine.** Finite facts about the free polynomials; the checkers of [OA Curl identity] and [OA Chiral ring relation] compute them.
`one`, `chi`, `live`: [OA `overlap_curl_identity_dec27.md` §1, l. 91-101]; `low`, `turn`: [OA `overlap_chiral_ring_relation_dec27.md` §4]. The notes state `low` and `turn` for one charge; here
the charge does not occur, and an exact computation of the kernels gives the same.
`one`: the type `(0,1)` occurs at most once up to dimension four. `chi`: `tr λ̄₊F̄₊₊`. `live`: `Q̄⁰_+` does not annihilate it.
`low`: there is no closed left scalar of right weight `3/2` up to dimension four. `turn`: for `C⁰ = tr p_α c p^α b`, the only closed one in dimension
`9/2`, and `g = z₁z₂`, the bracket is the infinitesimal left rotation, up to variations [Lemma 4 (b), (c), and "Parts of different dimension"
in the proof of Theorem 1 (a)]. -/
structure FreeFacts (M : Free) : Prop where
  one : ∃ E₀ : M.X 8, ∀ E, M.LS 8 2 E → M.High 8 E → ∃ c : ℂ, E = c • E₀
  chi : ∃ χ : M.X 7, χ ≠ 0 ∧ M.LS 7 3 χ ∧ M.High 7 χ
  live : ∀ χ : M.X 7, χ ≠ 0 → M.LS 7 3 χ → M.High 7 χ → M.δb 7 1 χ ≠ 0
  low : ∀ E : M.X 8, M.LS 8 3 E → M.δb 8 0 E = 0 → E = 0
  turn : ∀ E : M.X 9, E ≠ 0 → M.LS 9 3 E → M.δb 9 0 E = 0 → ∃ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous 2 ∧ ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ n (j : ℤ) (v : M.X (n + 1)), M.δb (n + 1) 0 v = 0 → (∀ z : ℂˣ, M.rot (n + 1) (Sl2.dg z, 1) v = ((z ^ j : ℂˣ) : ℂ) • v) →
      ∃ w : M.X n, M.br g 9 (n + 1) (n + 1) E v = (κ * j) • v + M.δb n 0 w

/-! ## Convergence in the frame -/

namespace Frame
variable {F : Frame M T} {N : ℕ} {σ : ℕ → ℕ} {u u' : ℕ → T.L} {v v' : M.X N}

theorem To.unique (h : F.To N σ u v) (h' : F.To N σ u v') : v = v' := by
  obtain ⟨a, ha, la⟩ := h
  obtain ⟨b, hb, lb⟩ := h'
  have : a = b := funext fun i => Subtype.ext ((ha i).trans (hb i).symm)
  exact tendsto_nhds_unique la (this ▸ lb)

theorem To.congr (h : F.To N σ u v) (e : ∀ i, u i = u' i) : F.To N σ u' v := (funext e : u = u') ▸ h

theorem To.add (h : F.To N σ u v) (h' : F.To N σ u' v') : F.To N σ (fun i => u i + u' i) (v + v') := by
  obtain ⟨a, ha, la⟩ := h
  obtain ⟨b, hb, lb⟩ := h'
  exact ⟨fun i => a i + b i, fun i => by simp [ha, hb], by simpa using la.add lb⟩

theorem To.smul (c : ℂ) (h : F.To N σ u v) : F.To N σ (fun i => c • u i) (c • v) := by
  obtain ⟨a, ha, la⟩ := h
  exact ⟨fun i => c • a i, fun i => by simp [ha], by simpa using la.const_smul c⟩

theorem To.zero : F.To N σ (fun _ => 0) 0 := ⟨fun _ => 0, fun _ => rfl, by simp⟩

theorem To.sub (h : F.To N σ u v) (h' : F.To N σ u' v') : F.To N σ (fun i => u i - u' i) (v - v') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem To.comp {τ : ℕ → ℕ} (h : F.To N σ u v) (hτ : Tendsto τ atTop atTop) : F.To N (σ ∘ τ) (u ∘ τ) v := by
  obtain ⟨a, ha, la⟩ := h
  exact ⟨a ∘ τ, fun i => ha _, la.comp hτ⟩

/-- Each free vector is a limit. -/
theorem lift (F : Frame M T) (N : ℕ) (σ : ℕ → ℕ) (v : M.X N) : F.To N σ (fun i => ((F.J N (σ i)).symm v : T.L)) v :=
  ⟨fun i => (F.J N (σ i)).symm v, fun _ => rfl, by simp⟩

/-- A unit vector in the span of `x` and `K`, orthogonal to `K`. -/
theorem _root_.LatticeDag.RingSplit.nearest {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] (K : Submodule ℂ X) {x : X}
    (h : x ∉ K) : ∃ t : ℂ, ∃ b ∈ K, ‖t • x + b‖ = 1 ∧ ∀ z ∈ K, ⟪z, t • x + b⟫_ℂ = 0 := by
  let p : X := x - K.orthogonalProjection x
  have p0 : p ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e]; exact Submodule.coe_mem _)
  let t : ℂ := ((‖p‖⁻¹ : ℝ) : ℂ)
  have e : t • x + -(t • (K.orthogonalProjection x : X)) = t • p := by simp [p, smul_sub, sub_eq_add_neg]
  refine ⟨t, _, K.neg_mem (K.smul_mem t (Submodule.coe_mem (K.orthogonalProjection x))), ?_, fun z hz => ?_⟩
  · rw [e, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 p0)
  · rw [e, inner_smul_right, (Submodule.mem_orthogonal _ _).1 (K.sub_orthogonalProjection_mem_orthogonal x) z hz, mul_zero]

/-- **Compactness.** If `V` is not in `B`, multiples of `V` plus elements of `B` converge along a subsequence to a unit vector that is
orthogonal to all limits of elements of `B`. -/
theorem extremal (F : Frame M T) (σ : ℕ → ℕ) {V : T.L} (hV : V ∈ T.dim N) (B : Submodule ℂ T.L) (hn : V ∉ B) :
    ∃ (τ : ℕ → ℕ) (t : ℕ → ℂ) (b : ℕ → T.L) (v : M.X N), StrictMono τ ∧ ‖v‖ = 1 ∧ (∀ i, b i ∈ B) ∧
      F.To N (σ ∘ τ) (fun i => t i • V + b i) v ∧
      ∀ (b' : ℕ → T.L) x, (∀ i, b' i ∈ B) → F.To N (σ ∘ τ) b' x → ⟪x, v⟫_ℂ = 0 := by
  have key (i) : ∃ t : ℂ, ∃ b ∈ B, ∃ w : T.dim N, (w : T.L) = t • V + b ∧ ‖F.J N (σ i) w‖ = 1 ∧
      ∀ z : T.dim N, (z : T.L) ∈ B → ⟪F.J N (σ i) z, F.J N (σ i) w⟫_ℂ = 0 := by
    obtain ⟨t, b, ⟨y, hy, rfl⟩, n, o⟩ := nearest ((B.comap (T.dim N).subtype).map (F.J N (σ i)).toLinearMap) (x := F.J N (σ i) ⟨V, hV⟩) (by
      rintro ⟨y, hy, e⟩
      have e' : y = ⟨V, hV⟩ := (F.J N (σ i)).injective e
      rw [e'] at hy
      exact hn hy)
    refine ⟨t, y, hy, t • ⟨V, hV⟩ + y, rfl, ?_, fun z hz => ?_⟩
    · rw [map_add, map_smul]; exact n
    · rw [map_add, map_smul]; exact o _ ⟨z, hz, rfl⟩
  choose t b hb w hw n o using key
  obtain ⟨v, vs, τ, hτ, lim⟩ := (isCompact_sphere (0 : M.X N) 1).tendsto_subseq (x := fun i => F.J N (σ i) (w i)) fun i => by simp [n i]
  refine ⟨τ, t ∘ τ, b ∘ τ, v, hτ, by simpa using vs, fun i => hb _, ⟨w ∘ τ, fun i => hw _, lim⟩, fun b' x hb' hx => ?_⟩
  obtain ⟨z, hz, lz⟩ := hx
  exact tendsto_nhds_unique (lz.inner lim) (tendsto_const_nhds.congr fun i => (o _ _ (hz i ▸ hb' i)).symm)

/-- A nonzero field has a nonzero normalized limit. -/
theorem normal (F : Frame M T) (σ : ℕ → ℕ) {V : T.L} (hV : V ∈ T.dim N) (h0 : V ≠ 0) :
    ∃ (τ : ℕ → ℕ) (t : ℕ → ℂ) (v : M.X N), StrictMono τ ∧ v ≠ 0 ∧ F.To N (σ ∘ τ) (fun i => t i • V) v := by
  obtain ⟨τ, t, b, v, h, n, hb, l, -⟩ := F.extremal σ hV ⊥ (by simpa using h0)
  exact ⟨τ, t, v, h, fun e => by simp [e] at n, l.congr fun i => by rw [(Submodule.mem_bot ℂ).1 (hb i), add_zero]⟩

section limits
variable (h : F.Free3)
include h

/-- Limits of closed fields are closed. -/
theorem closed_lim {α : Fin 2} (hσ : Tendsto σ atTop atTop) (l : F.To N σ u v) (c : ∀ i, T.δb α (u i) = 0) : M.δb N α v = 0 :=
  ((h.δb α N σ u v hσ l).congr (u' := fun _ => 0) fun i => by rw [c, smul_zero]).unique To.zero

theorem scalar_lim (hσ : Tendsto σ atTop atTop) {n : ℕ} {V : T.L} (hV : T.LeftScalar n V) {t : ℕ → ℂ} (l : F.To N σ (fun i => t i • V) v) : M.LS N n v :=
  ⟨fun A => (h.rot (A, 1) N σ _ _ hσ l).unique (l.congr fun i => by rw [map_smul, hV.1]),
   fun z => (h.rot (1, Sl2.dg z) N σ _ _ hσ l).unique ((l.smul _).congr fun i => by
    rw [map_smul, hV.2 z _ (by simp [Sl2.dg]), smul_comm])⟩

theorem high_lim (hσ : Tendsto σ atTop atTop) {V : T.L} (hV : Highest T V) {t : ℕ → ℂ} (l : F.To N σ (fun i => t i • V) v) : M.High N v :=
  fun z => (h.rot (1, Sl2.up z) N σ _ _ hσ l).unique (l.congr fun i => by rw [map_smul, hV])

end limits
end Frame

/-! ## The table of spins -/

theorem spins (h : ∃ F : Frame M T, F.Free3) (f : FreeFacts M) (ro : LabelRotations T) :
    (∃ E₀ : T.L, ∀ E ∈ T.dim 8, T.LeftScalar 2 E → Highest T E → ∃ c : ℂ, E = c • E₀) ∧
    ∃ χ ∈ T.dim 7, T.LeftScalar 3 χ ∧ Highest T χ ∧ T.δb 1 χ ≠ 0 := by
  obtain ⟨F, h⟩ := h
  constructor
  · obtain ⟨e, he⟩ := h.same 8
    obtain ⟨E₀, one⟩ := f.one
    refine ⟨(e.symm E₀ : T.dim 8), fun E hE hs hh => ?_⟩
    obtain ⟨c, hc⟩ := one (e ⟨E, hE⟩) ⟨fun A => (he (A, 1) ⟨E, hE⟩ ⟨E, hE⟩ (hs.1 A).symm).symm, fun z => by
        rw [← he (1, Sl2.dg z) ⟨E, hE⟩ ((z : ℂ) ^ 2 • ⟨E, hE⟩) (hs.2 z _ (by simp [Sl2.dg])).symm, map_smul]⟩
      fun t => (he (1, Sl2.up t) ⟨E, hE⟩ ⟨E, hE⟩ (hh t).symm).symm
    refine ⟨c, ?_⟩
    have : (⟨E, hE⟩ : T.dim 8) = c • e.symm E₀ := by rw [← map_smul, ← hc, e.symm_apply_apply]
    exact congrArg Subtype.val this
  · obtain ⟨e, he⟩ := h.same 7
    obtain ⟨χ, χ0, hs, hh⟩ := f.chi
    have tr (g) (c : ℂ) (k : M.rot 7 g χ = c • χ) : T.rot g (e.symm χ : T.dim 7) = c • ((e.symm χ : T.dim 7) : T.L) := by
      have a := he g (e.symm χ) ⟨T.rot g (e.symm χ : T.dim 7), ro.rot_dim g 7 _ (Subtype.coe_prop _)⟩ rfl
      rw [e.apply_symm_apply, k] at a
      have b := congrArg e.symm a
      rw [e.symm_apply_apply, map_smul] at b
      exact congrArg Subtype.val b
    have ls : T.LeftScalar 3 (e.symm χ : T.dim 7) := ⟨fun A => by simpa using tr (A, 1) 1 (by simpa using hs.1 A), weight_iff fun z => tr _ _ (hs.2 z)⟩
    have hi : Highest T (e.symm χ : T.dim 7) := fun t => by simpa using tr (1, Sl2.up t) 1 (by simpa using hh t)
    refine ⟨_, Subtype.coe_prop _, ls, hi, fun zero => ?_⟩
    obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id (Subtype.coe_prop (e.symm χ)) (by simpa using χ0)
    exact f.live v v0 (Frame.scalar_lim h hτ.tendsto_atTop ls l) (Frame.high_lim h hτ.tendsto_atTop hi l)
      (Frame.closed_lim h hτ.tendsto_atTop l fun i => by rw [map_smul, zero, smul_zero])

variable {P : Programme}

/-- **`SpinTable` from the core leaf and the finite facts.** -/
theorem spinTable (core : ShortDistanceFrame M P) (f : FreeFacts M) (hL : P.LorentzRestored) : SpinTable P := fun s e _ =>
  let ⟨F, h, _⟩ := core s e (hL s e).1
  spins ⟨F, h⟩ f (hL s e).1

end LatticeDag.RingSplit
