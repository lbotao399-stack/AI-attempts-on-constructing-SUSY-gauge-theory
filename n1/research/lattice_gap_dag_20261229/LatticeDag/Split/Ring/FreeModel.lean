import LatticeDag.Split.Ring.Frame
import LatticeDag.Split.Ring.SuperAlg

/-!
# The free vector multiplet `freeM`

`OA` is `n1/research/overlap_adjoint_20261205`. This file defines the free data `freeM : Free` of `ShortDistanceFrame`, `FreeFacts` and `ScalarStep`.
It has no parameter. The gauge group is `SU(2)`, as in the notes. Dimensions are counted in halves.

* The fields, [OA `overlap_schedule_symmetry_dec26.md`, lines 133-145]: "Let `X_α, X̄_α̇` and `F_{αβ}, F̄_{α̇β̇}` be the components of the free gluino and curvature
  in two-component notation. The only contractions at different points are `X` with `X̄` and `F` with `F̄`. `𝒱_w̄/𝒩⁰` is the space of invariant polynomials of dimension
  at most `w̄` in their jets modulo the free equations. Let `Q⁰_α, Q̄⁰_α̇` be the derivations with `Q⁰_αX_β=k₁F_{αβ}`, `Q⁰_αF̄_{α̇β̇}=k₂∂_{αα̇}X̄_β̇`, `Q⁰_αX̄=Q⁰_αF=0`,
  `{Q⁰_α,Q̄⁰_α̇}=a t^ν_{αα̇}∂_ν`, (6) and the mirror for `Q̄⁰`." Here `λ = X`.
* The jets, [OA `overlap_chiral_ring_relation_dec27.md`, lines 201-204]: "The jets of order `n` of the four letters are the polynomials in two spinors `μ, μ̄` of the
  bidegrees `(n+1,n)`, `(n,n+1)`, `(n+2,n)`, `(n,n+2)`. By (6) of Symmetry, up to nonzero factors, `q⁰` is the multiplication by `μ̄_-`, from `λ̄` to `F̄` and from
  `F` to `λ`." So `∂_{αα̇}` is the multiplication by `μ_α μ̄_α̇`. This is the space modulo the free equations: no quotient is needed.
* The bracket, [same note, lines 123-132, Lemma 1]: "Up to phases `v_q` converges to `v⁰=v⁰_g(E⁰,V⁰)`. This is the part of dimension at most `w_*` in the short-distance
  expansion of the same shell with `a_q=1` and slowly varying `f` in the free theory." The shell is (6), lines 114-117, with the cutoffs of lines 111-113:
  "`𝒮_g(E,V)(f)=a_q^{-4}∫dz∫∫dx dy θ_z(y)f(y) g(z(x-y)) [(d₁χ_z)Q₂E-(d₂χ_z)Q₁E](x) V(y)`". With `u = x - y` and `V` at the point `y` the integral over `z` replaces
  `χ` by its average `cut` with `θ`, and `f` is not expanded.

Normalization. All constants `k₁, k₂, a` are one; the contractions then follow from the Ward identities up to one common factor. Other values are related by a factor for each
letter. These maps commute with the rotations and multiply `Q̄⁰` and the bracket with numbers. A `Frame` can absorb them in `J` and `c`; `Shell` does not see a factor of `br`.
The note allows all radial `χ`, `θ` with the stated supports; here one choice is fixed.

`check_free_model.py` repeats these definitions in exact arithmetic and checks them: the algebra (6), the propagator, the Ward identities, the numbers 6, 24, 69 of fields,
and the statements `FreeFacts freeM` (`turn` up to dimension six).
-/

noncomputable section

open scoped Topology
open MeasureTheory Complex Matrix GoT GoT.WardLib LatticeGap

namespace LatticeDag.RingSplit.FreeModel

/-! ## Letters -/

/-- Polynomials in two spinors `μ, μ̄`, with the dotted index `0 = -`, `1 = +`. -/
abbrev Spin : Type := MvPolynomial (Fin 2 ⊕ Fin 2) ℂ
abbrev μ (α : Fin 2) : Spin := .X (.inl α)
abbrev μb (α : Fin 2) : Spin := .X (.inr α)

/-- A pair of polynomials for each colour: `(F, F̄)` for the commuting and `(λ, λ̄)` for the anticommuting letters. -/
abbrev Lett : Type := Fin 3 → Spin × Spin
abbrev Alg : Type := Sup Lett Lett

/-- The same map for each colour. -/
def cw (h : Spin × Spin →ₗ[ℂ] Spin × Spin) : Lett →ₗ[ℂ] Lett := h.compLeft (Fin 3)
/-- Multiplication by `p` on the first (second) entry; zero on the other entry. -/
def m₁ (p : Spin) : Lett →ₗ[ℂ] Lett := cw (.inl ℂ _ _ ∘ₗ .mulLeft ℂ p ∘ₗ .fst ℂ _ _)
def m₂ (p : Spin) : Lett →ₗ[ℂ] Lett := cw (.inr ℂ _ _ ∘ₗ .mulLeft ℂ p ∘ₗ .snd ℂ _ _)

theorem ok_odd (h₀ h₁ : Lett →ₗ[ℂ] Lett) : Ok (-1) (od ∘ₗ h₀ : Lett →ₗ[ℂ] Alg) (ev ∘ₗ h₁) :=
  ⟨by norm_num, fun _ _ => (ev_od _ _).symm, fun _ _ => by simpa using od_od _ _, fun _ _ => ev_ev _ _, fun _ _ => by simpa using ev_od _ _⟩

/-- `Q⁰_α λ_β = F_{αβ}`, `Q⁰_α F̄_{α̇β̇} = ∂_{αα̇}λ̄_β̇`, `Q⁰_α λ̄ = Q⁰_α F = 0`. -/
def Q (α : Fin 2) : Module.End ℂ Alg := der (ok_odd (m₂ (μ α)) (m₁ (μ α)))
/-- The mirror: `Q̄⁰_α̇ λ̄_β̇ = F̄_{α̇β̇}`, `Q̄⁰_α̇ F_{αβ} = ∂_{αα̇}λ_β`, `Q̄⁰_α̇ λ = Q̄⁰_α̇ F̄ = 0`. -/
def Qb (α : Fin 2) : Module.End ℂ Alg := der (ok_odd (m₁ (μb α)) (m₂ (μb α)))

/-- The natural rotations: lower indices transform with the inverse matrices, as in `LabelRules`. -/
def rotA (g : SL2 × SL2) : Alg →ₐ[ℂ] Alg :=
  let r : Spin →ₗ[ℂ] Spin := (MvPolynomial.aeval (Sum.elim (fun α => ∑ β, ((g.1⁻¹).1 α β) • μ β) fun α => ∑ β, ((g.2⁻¹).1 α β) • μb β)).toLinearMap
  sub (cw (r.prodMap r)) (cw (r.prodMap r))

/-- The gauge group acts on the adjoint colour index by `SO(3)`. -/
def colour (R : Matrix (Fin 3) (Fin 3) ℝ) : Alg →ₐ[ℂ] Alg :=
  let r : Lett →ₗ[ℂ] Lett := LinearMap.pi fun c => ∑ c', (R c c' : ℂ) • LinearMap.proj c'
  sub r r

/-! ## The space `𝒱/𝒩⁰` -/

/-- A letter: type `λ, λ̄, F, F̄`, colour, monomial in `μ, μ̄`. -/
abbrev Name : Type := Fin 4 × Fin 3 × (Fin 2 → ℕ) × (Fin 2 → ℕ)

def Name.poly (l : Name) : Spin := (∏ α, μ α ^ l.2.2.1 α) * ∏ α, μb α ^ l.2.2.2 α
def Name.letter (l : Name) : Alg :=
  ![od (Pi.single l.2.1 (l.poly, 0)), od (Pi.single l.2.1 (0, l.poly)), ev (Pi.single l.2.1 (l.poly, 0)), ev (Pi.single l.2.1 (0, l.poly))] l.1
/-- The bidegree is `(n+1,n)`, `(n,n+1)`, `(n+2,n)`, `(n,n+2)`. -/
def Name.Good (l : Name) : Prop := (∑ α, l.2.2.1 α : ℤ) - ∑ α, (l.2.2.2 α : ℤ) = ![1, -1, 2, -2] l.1
/-- Twice the dimension: `3 + 2n` for `λ, λ̄` and `4 + 2n` for `F, F̄`. -/
def Name.wt (l : Name) : ℕ := ∑ α, l.2.2.1 α + ∑ α, l.2.2.2 α + 2

def word (L : List Name) : Alg := (L.map Name.letter).prod
def wt (L : List Name) : ℕ := (L.map Name.wt).sum

/-- The invariant polynomials without constant term of dimension at most `N/2`. -/
def Low (N : ℕ) : Submodule ℂ Alg :=
  Submodule.span ℂ (word '' {L | L ≠ [] ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ N}) ⊓ ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, LinearMap.eqLocus (colour R).toLinearMap .id
/-- The polynomials of larger dimension, and the constants. -/
def Hi (N : ℕ) : Submodule ℂ Alg := Submodule.span ℂ (word '' {L | (∀ l ∈ L, l.Good) ∧ (L = [] ∨ N < wt L)})

abbrev dimF (N : ℕ) : ℕ := Module.finrank ℂ (Low N)
abbrev E (N : ℕ) : Type := EuclideanSpace ℂ (Fin (dimF N))

theorem finite_words (N : ℕ) : {L : List Name | L ≠ [] ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ N}.Finite := by
  have h : {l : Name | l.wt ≤ N}.Finite := by
    refine ((Set.finite_univ (α := Fin 4)).prod ((Set.finite_univ (α := Fin 3)).prod
      ((Set.finite_Iic (fun _ : Fin 2 => N)).prod (Set.finite_Iic (fun _ : Fin 2 => N))))).subset fun l hl => ?_
    simp only [Name.wt, Set.mem_setOf_eq, Fin.sum_univ_two] at hl
    refine ⟨trivial, trivial, fun α => ?_, fun α => ?_⟩ <;> fin_cases α <;> simp <;> omega
  have : Finite {l : Name // l.wt ≤ N} := h
  refine ((List.finite_length_le {l : Name // l.wt ≤ N} N).image (List.map Subtype.val)).subset fun L ⟨_, _, hL⟩ => ?_
  have a : ∀ l ∈ L, l.wt ≤ N := fun l hl => (List.single_le_sum (by simp) _ (List.mem_map_of_mem hl)).trans hL
  have b : L.length ≤ wt L := by
    simpa [wt] using List.card_nsmul_le_sum (L.map Name.wt) 1 (by simp only [Name.wt, List.mem_map]; rintro _ ⟨l, _, rfl⟩; omega)
  lift L to List {l : Name // l.wt ≤ N} using a
  exact ⟨L, by simpa using b.trans hL, rfl⟩

instance (N : ℕ) : FiniteDimensional ℂ (Low N) :=
  have := FiniteDimensional.span_of_finite ℂ ((finite_words N).image word)
  Submodule.finiteDimensional_of_le inf_le_left

/-- `μ ↦ 2μ`, `μ̄ ↦ 2μ̄`, and a factor `4` for each letter: a word is multiplied with `2 ^ wt`. -/
def double : Spin →ₗ[ℂ] Spin := (4 : ℂ) • (MvPolynomial.aeval fun i => MvPolynomial.C 2 * (.X i : Spin)).toLinearMap
def scale : Alg →ₐ[ℂ] Alg := sub (cw (double.prodMap double)) (cw (double.prodMap double))

theorem double_poly (l : Name) : double l.poly = (2 : ℂ) ^ l.wt • l.poly := by
  simp only [double, Name.poly, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, Name.wt,
    MvPolynomial.smul_eq_C_mul, Fin.sum_univ_two, Fin.prod_univ_two, μ, μb, pow_add]
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, map_pow]; ring

theorem cw_single (h : Spin × Spin →ₗ[ℂ] Spin × Spin) (i : Fin 3) (x : Spin × Spin) : cw h (Pi.single i x) = (Pi.single i (h x) : Lett) := by
  funext j
  change h ((Pi.single i x : Lett) j) = _
  by_cases e : j = i
  · subst e; simp
  · simp [e]

theorem scale_letter (l : Name) : scale l.letter = (2 : ℂ) ^ l.wt • l.letter := by
  have h (x : Spin × Spin) (hx : double.prodMap double x = (2 : ℂ) ^ l.wt • x) :
      cw (double.prodMap double) (Pi.single l.2.1 x) = (2 : ℂ) ^ l.wt • (Pi.single l.2.1 x : Lett) := by rw [cw_single, hx, Pi.single_smul]
  have h₁ := h (l.poly, 0) (by simp [double_poly])
  have h₂ := h (0, l.poly) (by simp [double_poly])
  unfold Name.letter scale sub
  generalize l.1 = t
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, lift_od, lift_ev, LinearMap.comp_apply, h₁, h₂, map_smul]

theorem scale_word (L : List Name) : scale (word L) = (2 : ℂ) ^ wt L • word L := by
  induction L with
  | nil => simp [word, wt]
  | cons l L ih => simp only [word, wt, List.map_cons, List.prod_cons, List.sum_cons, map_mul, pow_add] at ih ⊢; rw [ih, scale_letter, smul_mul_smul_comm]

theorem _root_.iSupIndep.disjoint_compl {V : Type*} [AddCommGroup V] [Module ℂ V] {S : ℕ → Submodule ℂ V} (h : iSupIndep S) (s : Set ℕ) :
    Disjoint (⨆ k ∈ s, S k) (⨆ k ∈ sᶜ, S k) := by
  classical
  refine Submodule.disjoint_def.2 fun x hx hy => ?_
  obtain ⟨f, rfl⟩ := (Submodule.mem_biSup_iff_exists_dfinsupp (· ∈ s) S x).1 hx
  obtain ⟨g, hg⟩ := (Submodule.mem_biSup_iff_exists_dfinsupp (· ∈ sᶜ) S _).1 hy
  have e := h.dfinsupp_lsum_injective hg
  have : f.filter (· ∈ s) = 0 := by
    ext k
    by_cases hk : k ∈ s
    · rw [← e, DFinsupp.filter_apply_neg _ (by simpa using hk)]; rfl
    · rw [DFinsupp.filter_apply_neg _ hk]; rfl
  rw [this, map_zero]

theorem disjoint (N : ℕ) : Disjoint (Low N) (Hi N) := by
  have ind : iSupIndep fun k : ℕ => Module.End.eigenspace scale.toLinearMap ((2 : ℂ) ^ k) :=
    (Module.End.eigenspaces_iSupIndep scale.toLinearMap).comp fun a b h => by
      have : ((2 ^ a : ℕ) : ℂ) = (2 ^ b : ℕ) := by push_cast; exact h
      exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)
  have mem (S : Set ℕ) (L) (h : wt L ∈ S) : word L ∈ ⨆ k ∈ S, Module.End.eigenspace scale.toLinearMap ((2 : ℂ) ^ k) :=
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (Module.End.mem_eigenspace_iff.2 (scale_word L)))
  refine (ind.disjoint_compl (Set.Icc 1 N)).mono (inf_le_left.trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨L, ⟨h, _, hN⟩, rfl⟩
    refine mem _ L ⟨?_, hN⟩
    obtain ⟨l, L, rfl⟩ := List.exists_cons_of_ne_nil h
    simp [wt, Name.wt]; omega
  · rintro _ ⟨L, ⟨_, h⟩, rfl⟩
    refine mem _ L fun ⟨a, b⟩ => ?_
    rcases h with rfl | h
    · simp [wt] at a
    · omega

/-- Coordinates of `Low N`, and the projection that forgets the larger dimensions and the constants. -/
theorem exists_coord (N : ℕ) : ∃ x : (E N →ₗ[ℂ] Alg) × (Alg →ₗ[ℂ] E N),
    LinearMap.range x.1 = Low N ∧ x.2 ∘ₗ x.1 = .id ∧ ∀ y ∈ Hi N, x.2 y = 0 := by
  let e : E N ≃ₗ[ℂ] Low N := (WithLp.linearEquiv 2 ℂ _).trans (Module.finBasis ℂ (Low N)).equivFun.symm
  obtain ⟨p, hp⟩ := ((Hi N).mkQ ∘ₗ (Low N).subtype).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← Submodule.disjoint_iff_comap_eq_bot]; exact disjoint N)
  refine ⟨((Low N).subtype ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ p ∘ₗ (Hi N).mkQ), ?_, ?_, fun y hy => ?_⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  · ext1 v; have := LinearMap.congr_fun hp (e v); simp only [LinearMap.comp_apply] at this ⊢; simp_all
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero, map_zero]

def inc (N : ℕ) : E N →ₗ[ℂ] Alg := (exists_coord N).choose.1
def pr (N : ℕ) : Alg →ₗ[ℂ] E N := (exists_coord N).choose.2

theorem coord (N : ℕ) : LinearMap.range (inc N) = Low N ∧ pr N ∘ₗ inc N = .id ∧ ∀ y ∈ Hi N, pr N y = 0 := (exists_coord N).choose_spec

/-! ## The free product and the shell -/

/-- Space, and the coordinates `z_α`, `y_α` on it: `p_α = ∂_{α+} = ∂/∂z_α`, `d_α = ∂_{α-} = ∂/∂y_α`, `s = z₀y₁ - z₁y₀ = |u|²`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
def z (u : E4) : Fin 2 → ℂ := ![u 0 + u 1 * I, u 2 + u 3 * I]
def y (u : E4) : Fin 2 → ℂ := ![-(starRingEnd ℂ (z u 1)), starRingEnd ℂ (z u 0)]

/-- The free propagator. For a polynomial `f(μ, μ̄)` this is `f(∂) s⁻¹` at `u`, where `μ_α μ̄_α̇` stands for `∂_{αα̇}`. The formula for a monomial of the
bidegree `(k,k)` is the expansion of `s⁻¹(u + ξξ̄) = (s + β)⁻¹`, `β = Σ ξ_α ξ̄_α̇ ∂_{αα̇}s`. -/
def prop (u : E4) : Spin →ₗ[ℂ] ℂ :=
  let β : Spin := .C (y u 1) * μ 0 * μb 1 - .C (y u 0) * μ 1 * μb 1 - .C (z u 1) * μ 0 * μb 0 + .C (z u 0) * μ 1 * μb 0
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun m =>
    let k := m (.inl 0) + m (.inl 1)
    (-1) ^ k * (∏ i, ((m i).factorial : ℂ)) / k.factorial * (β ^ k).coeff m / ((‖u‖ : ℂ) ^ 2) ^ (k + 1)

/-- `μ ↦ -μ`: this puts the sign of the derivatives on the second letter of a contraction. -/
def flip : Spin →ₐ[ℂ] Spin := MvPolynomial.aeval (Sum.elim (fun α => -μ α) μb)

/-- `Σ_c ⟨l_c(u) l'_c(0)⟩` for the types `(first, second)` and, with the factor `ε`, `(second, first)`. -/
def pair (ε : ℂ) (u : E4) : Lett →ₗ[ℂ] Lett →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun l l' => ∑ c, prop u ((l c).1 * flip (l' c).2 + ε • ((l c).2 * flip (l' c).1)))
    (fun _ _ _ => by simp only [← Finset.sum_add_distrib, ← map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, smul_add]; congr! 2; abel)
    (fun r _ _ => by simp only [Finset.smul_sum, ← map_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, smul_add, smul_comm r ε])
    (fun _ _ _ => by simp only [← Finset.sum_add_distrib, ← map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]; simp only [map_add, mul_add, smul_add]; congr! 1; abel)
    (fun r _ _ => by simp only [Finset.smul_sum, ← map_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]; simp only [map_smul, mul_smul_comm, map_add, smul_add, smul_comm r ε])

/-- The free product `A(u) V(0)`, expanded at `0`. The Taylor series of `A` is cut after the order `n`; the omitted terms have a dimension above `n/2`.
Contractions: `⟨λ λ̄⟩ = ∂s⁻¹`, `⟨F F̄⟩ = -∂∂s⁻¹`, as the Ward identities of `Q⁰`, `Q̄⁰` ask. -/
def ope (n : ℕ) (u : E4) : Alg →ₗ[ℂ] Alg →ₗ[ℂ] Alg :=
  let t : Spin := ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((k.factorial : ℂ)⁻¹) * (∑ α, (.C (z u α) * μ α * μb 1 + .C (y u α) * μ α * μb 0)) ^ k
  let c : Lett × Lett →ₗ[ℂ] Lett := (cw (.prodMap (.mulLeft ℂ t) (.mulLeft ℂ t))).coprod .id
  (wick (-pair 1 u) (pair (-1) u)).toLinearMap.compr₂ (sub c c).toLinearMap |>.compl₂ (sub (.inr ℂ _ _) (.inr ℂ _ _)).toLinearMap

/-- The cutoffs, radial by definition: `χ = 1` on `|x| ≤ 2` with support in `|x| ≤ 3`, `θ` with support in `|x| ≤ 1`. `cut` is the average of `χ` with the weight `θ/∫θ`.
(The bump functions `ContDiffBump` of Mathlib are not known to be radial.) -/
def χ (x : E4) : ℝ := Real.smoothTransition (3 - ‖x‖)
def θ (x : E4) : ℝ := Real.smoothTransition (2 - 2 * ‖x‖)
def cut (u : E4) : ℝ := (∫ w, θ w)⁻¹ * ∫ w, θ w * χ (u + w)
/-- `d_α cut`: `∂/∂y₀ = -∂/∂z̄₁`, `∂/∂y₁ = ∂/∂z̄₀`. -/
def dcut (α : Fin 2) (u : E4) : ℂ :=
  let D (i : Fin 4) : ℂ := fderiv ℝ cut u (EuclideanSpace.single i 1)
  ![-(D 2 + I * D 3) / 2, (D 0 + I * D 1) / 2] α

/-- The shell before the integration over `u = x - y`. -/
def shell (g : MvPolynomial (Fin 2) ℂ) (a b n : ℕ) (u : E4) : E a →ₗ[ℂ] E b →ₗ[ℂ] E n :=
  g.eval (z u) • (((dcut 0 u • ope n u ∘ₗ Q 1 - dcut 1 u • ope n u ∘ₗ Q 0) ∘ₗ inc a).compl₂ (inc b)).compr₂ (pr n)

/-- `v⁰_g(E⁰, V⁰)`. -/
def bracket (g : MvPolynomial (Fin 2) ℂ) (a b n : ℕ) : E a →ₗ[ℂ] E b →ₗ[ℂ] E n :=
  let c : (E b →ₗ[ℂ] E n) →ₗ[ℂ] E b →L[ℂ] E n := LinearMap.toContinuousLinearMap.toLinearMap
  let L (u : E4) : E a →L[ℂ] E b →L[ℂ] E n := (c ∘ₗ shell g a b n u).toContinuousLinearMap
  (LinearMap.toContinuousLinearMap.symm.toLinearMap : (E b →L[ℂ] E n) →ₗ[ℂ] E b →ₗ[ℂ] E n) ∘ₗ (∫ u, L u).toLinearMap

/-- **The free vector multiplet.** -/
def freeM : Free where
  d := dimF
  rot N g := pr N ∘ₗ (rotA g).toLinearMap ∘ₗ inc N
  δb N α := pr (N + 1) ∘ₗ Qb α ∘ₗ inc N
  inc N := pr (N + 1) ∘ₗ inc N
  br := bracket

end LatticeDag.RingSplit.FreeModel
