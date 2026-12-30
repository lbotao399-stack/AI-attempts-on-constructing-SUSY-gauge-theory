import LatticeDag.Split.Ring.FreeModel

/-!
# The free multiplet: the maps used in the proofs of `FreeFacts freeM` and `ScalarStep freeM`

Only definitions, and the interface between `Low`, `Hi`, `inc`, `pr` and the algebra.
Convention: `rotA` acts with the inverse matrix, so `rotA (dg z, 1)` multiplies `μ₀` with `z⁻¹` and `μ₁` with `z`, and the same for `μ̄`.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Graded pieces, invariants, weights -/

/-- The span of the words in good letters with a weight (twice the dimension) in `S`. -/
def Wd (S : Set ℕ) : Submodule ℂ Alg := Submodule.span ℂ (word '' {L | (∀ l ∈ L, l.Good) ∧ wt L ∈ S})
/-- The invariants of the gauge group. -/
def Inv : Submodule ℂ Alg := ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, LinearMap.eqLocus (colour R).toLinearMap .id
/-- All invariant polynomials in good letters. -/
def Pol : Submodule ℂ Alg := Wd Set.univ ⊓ Inv

/-- `x` has weight `l` for the undotted torus. -/
def LW (l : ℤ) (x : Alg) : Prop := ∀ w : ℂˣ, rotA (Sl2.dg w, 1) x = ((w ^ l : ℂˣ) : ℂ) • x
/-- `x` has weight `r` for the dotted torus. -/
def RW (r : ℤ) (x : Alg) : Prop := ∀ w : ℂˣ, rotA (1, Sl2.dg w) x = ((w ^ r : ℂˣ) : ℂ) • x
/-- `x` does not change under undotted rotations. -/
def LInv (x : Alg) : Prop := ∀ A, rotA (A, 1) x = x

/-! ## Derivations -/

theorem ok_even (h₀ h₁ : Lett →ₗ[ℂ] Lett) : Ok 1 (ev ∘ₗ h₀ : Lett →ₗ[ℂ] Alg) (od ∘ₗ h₁) :=
  ⟨by norm_num, fun _ _ => ev_ev _ _, fun _ _ => by simpa using ev_od _ _, fun _ _ => (ev_od _ _).symm, fun _ _ => by simpa using od_od _ _⟩

/-- The parity: `λ, λ̄ ↦ -λ, -λ̄`. -/
def par : Alg →ₐ[ℂ] Alg := sub .id (-.id)
/-- The derivative `∂_{α -}` of all letters: multiplication by `μ_α μ̄_-`. -/
def Dd (α : Fin 2) : Module.End ℂ Alg :=
  let d : Lett →ₗ[ℂ] Lett := cw (.prodMap (.mulLeft ℂ (μ α * μb 0)) (.mulLeft ℂ (μ α * μb 0)))
  der (ok_even d d)

/-- `μ̄_- ↦ 0`. -/
def r0 : Spin →ₐ[ℂ] Spin := MvPolynomial.aeval (Sum.elim μ ![0, μb 1])
/-- The projection onto the polynomials in the letters `λ`, `F̄` without `μ̄_-`. This is the cohomology of `Q̄⁰_-`. -/
def red : Alg →ₐ[ℂ] Alg := sub (cw (.prodMap 0 r0.toLinearMap)) (cw (.prodMap r0.toLinearMap 0))
/-- Division by `μ̄_-`; monomials without `μ̄_-` go to zero. -/
def div : Spin →ₗ[ℂ] Spin := (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun m =>
  if m (.inr 0) = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single (.inr 0) 1) 1
/-- The homotopy: `F̄(p) ↦ λ̄(p/μ̄_-)`, `λ(p) ↦ F(p/μ̄_-)`, an odd derivation. -/
def hom : Module.End ℂ Alg := der (ok_odd (cw (.inr ℂ _ _ ∘ₗ div ∘ₗ .snd ℂ _ _)) (cw (.inl ℂ _ _ ∘ₗ div ∘ₗ .fst ℂ _ _)))

/-- On monomials `μ₀^i μ₁^j μ̄₀^a μ̄₁^k ↦ (i↓p (j+1)↓q - (i+1)↓p j↓q) μ₀^{i+1-p} μ₁^{j+1-q} μ̄₀^a μ̄₁^{k+2-p-q}`, `↓` the falling factorial. -/
def vfS (p q : ℕ) : Spin →ₗ[ℂ] Spin := (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun m =>
  let i := m (.inl 0); let j := m (.inl 1)
  ((i.descFactorial p * (j + 1).descFactorial q : ℂ) - (i + 1).descFactorial p * j.descFactorial q) •
    (μ 0 ^ (i + 1 - p) * μ 1 ^ (j + 1 - q) * μb 0 ^ m (.inr 0) * μb 1 ^ (m (.inr 1) + 2 - p - q))
/-- The derivation that the shell with `g = z₀^p z₁^q` around `C0` gives on the cohomology. -/
def vf (p q : ℕ) : Module.End ℂ Alg := der (ok_even (cw (.prodMap (vfS p q) (vfS p q))) (cw (.prodMap (vfS p q) (vfS p q))))

/-! ## Special fields -/

/-- One letter of the type `λ, λ̄, F, F̄` with colour `c` and polynomial `p`. -/
def lam (c : Fin 3) (p : Spin) : Alg := od (Pi.single c (p, 0) : Lett)
def lamb (c : Fin 3) (p : Spin) : Alg := od (Pi.single c (0, p) : Lett)
def Fbar (c : Fin 3) (p : Spin) : Alg := ev (Pi.single c (0, p) : Lett)

/-- `C⁰ = tr p_α c p^α b`, the closed left scalar of dimension `9/2`. -/
def C0 : Alg := ∑ c, (lam c (μ 0) * Fbar c (μ 1 * μb 1 ^ 3) - lam c (μ 1) * Fbar c (μ 0 * μb 1 ^ 3))
/-- `tr λ̄₊ F̄₊₊`. -/
def chi : Alg := ∑ c, lamb c (μb 1) * Fbar c (μb 1 ^ 2)

/-! ## The shell around `C0` on the cohomology -/

/-- The derivative `∂/∂y_α` of a function, as in `dcut`. -/
def dy (α : Fin 2) (f : E4 → ℂ) (u : E4) : ℂ :=
  let D (i : Fin 4) : ℂ := fderiv ℝ f u (EuclideanSpace.single i 1)
  ![-(D 2 + I * D 3) / 2, (D 0 + I * D 1) / 2] α

/-- The Taylor polynomial at `μ̄_- = 0`. -/
def t0 (n : ℕ) (u : E4) : Spin :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((k.factorial : ℂ)⁻¹) * (.C (z u 0) * μ 0 * μb 1 + .C (z u 1) * μ 1 * μb 1) ^ k
/-- `q ↦ ⟨p(u) q(0)⟩` without the sign and colour of the letters. -/
def ct (u : E4) (p : Spin) : Spin →ₗ[ℂ] ℂ := prop u ∘ₗ .mulLeft ℂ p ∘ₗ flip.toLinearMap
/-- The contractions of `Q_α C0` with one letter of a polynomial in the cohomology. -/
def fl (α : Fin 2) (n : ℕ) (u : E4) : Module.End ℂ Alg :=
  let f₀ : Spin →ₗ[ℂ] Spin := (ct u (μ α * μ 1)).smulRight (t0 n u * (μ 0 * μb 1 ^ 3)) - (ct u (μ α * μ 0)).smulRight (t0 n u * (μ 1 * μb 1 ^ 3))
  let f₁ : Spin →ₗ[ℂ] Spin := (ct u (μ α * (μ 1 * μb 1 ^ 3))).smulRight (t0 n u * μ 0) - (ct u (μ α * (μ 0 * μb 1 ^ 3))).smulRight (t0 n u * μ 1)
  der (ok_even (cw (.inr ℂ _ _ ∘ₗ f₀ ∘ₗ .snd ℂ _ _)) (cw (.inl ℂ _ _ ∘ₗ f₁ ∘ₗ .fst ℂ _ _)))

/-! ## Interface of `Low`, `Hi`, `inc`, `pr` -/

theorem Wd_mono {S S' : Set ℕ} (h : S ⊆ S') : Wd S ≤ Wd S' := Submodule.span_mono (Set.image_mono fun _ hL => ⟨hL.1, h hL.2⟩)

theorem wt_pos {L : List Name} (h : L ≠ []) : 1 ≤ wt L := by
  obtain ⟨l, L, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [wt, Name.wt]; omega

theorem low_eq (N : ℕ) : Low N = Wd (Set.Icc 1 N) ⊓ Inv := by
  have : {L : List Name | L ≠ [] ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ N} = {L | (∀ l ∈ L, l.Good) ∧ wt L ∈ Set.Icc 1 N} := by
    ext L
    refine ⟨fun h => ⟨h.2.1, wt_pos h.1, h.2.2⟩, fun h => ⟨fun e => ?_, h.1, h.2.2⟩⟩
    have := h.2.1; rw [e] at this; simp [wt] at this
  unfold Low Wd Inv
  rw [this]

theorem hi_eq (N : ℕ) : Hi N = Wd ({0} ∪ Set.Ioi N) := by
  have : {L : List Name | (∀ l ∈ L, l.Good) ∧ (L = [] ∨ N < wt L)} = {L | (∀ l ∈ L, l.Good) ∧ wt L ∈ ({0} ∪ Set.Ioi N : Set ℕ)} := by
    ext L
    refine and_congr_right fun _ => or_congr ⟨fun e => by rw [e]; rfl, fun e => ?_⟩ Iff.rfl
    by_contra hn
    have := wt_pos hn
    rw [Set.mem_singleton_iff] at e; omega
  unfold Hi Wd
  rw [this]

theorem hi_anti {N K : ℕ} (h : N ≤ K) : Hi K ≤ Hi N := by
  rw [hi_eq, hi_eq]; exact Wd_mono (Set.union_subset_union_right _ (Set.Ioi_subset_Ioi h))

theorem low_mono {N K : ℕ} (h : N ≤ K) : Low N ≤ Low K := by
  rw [low_eq, low_eq]; exact inf_le_inf_right _ (Wd_mono (Set.Icc_subset_Icc_right h))

theorem low_pol {N : ℕ} {x : Alg} (h : x ∈ Low N) : x ∈ Pol := by
  rw [low_eq] at h; exact ⟨Wd_mono (Set.subset_univ _) h.1, h.2⟩

theorem inc_low {N : ℕ} (v : E N) : inc N v ∈ Low N := (coord N).1 ▸ LinearMap.mem_range_self _ v
theorem pr_inc {N : ℕ} (v : E N) : pr N (inc N v) = v := LinearMap.congr_fun (coord N).2.1 v
theorem pr_hi {N : ℕ} {x : Alg} (h : x ∈ Hi N) : pr N x = 0 := (coord N).2.2 x h
theorem inc_pr {N : ℕ} {x : Alg} (h : x ∈ Low N) : inc N (pr N x) = x := by
  rw [← (coord N).1] at h; obtain ⟨v, rfl⟩ := h; rw [pr_inc]
theorem inc_inj {N : ℕ} {v w : E N} (h : inc N v = inc N w) : v = w := by rw [← pr_inc v, h, pr_inc]

end Recon.Free
