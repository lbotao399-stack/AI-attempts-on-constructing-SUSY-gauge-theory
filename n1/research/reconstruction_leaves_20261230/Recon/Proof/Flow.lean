import Recon.Proof.FlowTools
import Recon.Proof.Cut

/-!
# The node `Flow`: the shell around `C0` acts on the cohomology as `vf p q`

`letter`: the formula for one letter and each linear function of its polynomial. Both sides are derivations, and the property `Ok1`
(integrable, and the formula
for each linear function) passes to products.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## One letter -/

/-- The two maps in `fl`: `(e, f) = (0, 3)` for `F̄` and `(3, 0)` for `λ`. -/
def fs (α : Fin 2) (n : ℕ) (u : E4) (e f : ℕ) : Spin →ₗ[ℂ] Spin :=
  (ct u (μ α * (μ 1 * μb 1 ^ e))).smulRight (t0 n u * (μ 0 * μb 1 ^ f)) - (ct u (μ α * (μ 0 * μb 1 ^ e))).smulRight (t0 n u * (μ 1 * μb 1 ^ f))

theorem fl_Fbar (α n u c p) : fl α n u (Fbar c p) = Fbar c (fs α n u 0 3 p) := by
  refine (der_ev' _ _).trans (congrArg ev ((cw_single _ _ _).trans ?_))
  simp only [fs, pow_zero, mul_one]; rfl
theorem fl_lam (α n u c p) : fl α n u (lam c p) = lam c (fs α n u 3 0 p) := by
  refine (der_od' _ _).trans (congrArg od ((cw_single _ _ _).trans ?_))
  simp only [fs, pow_zero, mul_one]; rfl

theorem vfS_mo3 (p q i j k : ℕ) : vfS p q (mo3 i j k) =
    ((i.descFactorial p * (j + 1).descFactorial q : ℂ) - (i + 1).descFactorial p * j.descFactorial q) • mo3 (i + 1 - p) (j + 1 - q)
        (k + 2 - p - q) := by
  let m : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![i, j] ![0, k])
  have h : mo3 i j k = MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by
    rw [MvPolynomial.coe_basisMonomials]; beta_reduce
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
    simp [m, Fin.prod_univ_two, mo3]
  rw [h, vfS, Basis.constr_basis]
  simp [m, mo3]

variable {κ : ℂ}

theorem letter (C : Cut) (s : Sph κ) (pp : PropPlus) {p q n i j k e f : ℕ} (h : e + k = i + j + 2) (h' : k + 1 = i + j + f)
    (hn : i + j + 1 ≤ n + p + q)
    (m : Spin →ₗ[ℂ] ℂ) :
    Integrable (fun u => z u 0 ^ p * z u 1 ^ q * (dcut 0 u * m (fs 1 n u e f (mo3 i j k)) - dcut 1 u * m (fs 0 n u e f (mo3 i j k)))) ∧
      ∫ u, z u 0 ^ p * z u 1 ^ q * (dcut 0 u * m (fs 1 n u e f (mo3 i j k)) - dcut 1 u * m (fs 0 n u e f (mo3 i j k))) = κ * m
          (vfS p q (mo3 i j k)) := by
  have a := one_t0 C s p q i (j + 1) n (by omega) (m ∘ₗ .mulRight ℂ (μ 0 * μb 1 ^ f))
  have b := one_t0 C s p q (i + 1) j n (by omega) (m ∘ₗ .mulRight ℂ (μ 1 * μb 1 ^ f))
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at a b
  have E : (fun u => z u 0 ^ p * z u 1 ^ q * (dcut 0 u * m (fs 1 n u e f (mo3 i j k)) - dcut 1 u * m (fs 0 n u e f (mo3 i j k)))) =
      fun u => ((i + j + 2).factorial : ℂ) * (kern p q i (j + 1) u * m (t0 n u * (μ 0 * μb 1 ^ f)) - kern p q (i + 1) j u * m
          (t0 n u * (μ 1 * μb 1 ^ f))) := by
    funext u
    simp only [fs, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul, ct_mo pp u _ _ h, kern, shl,
      show i + (j + 1) + 2 = i + j + 3 by ring, show i + 1 + j + 2 = i + j + 3 by ring]
    ring
  rw [E]
  refine ⟨(a.1.sub b.1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub a.1 b.1, a.2, b.2, vfS_mo3, map_smul, smul_eq_mul, show i + (j + 1) + 1 = i + j + 2 by ring,
    show i + 1 + j + 1 = i + j + 2 by ring]
  have x : (i.descFactorial p * (j + 1).descFactorial q : ℂ) * m (mo3 (i - p) (j + 1 - q) (i + (j + 1) - p - q) * (μ 0 * μb 1 ^ f)) =
      i.descFactorial p * (j + 1).descFactorial q * m (mo3 (i + 1 - p) (j + 1 - q) (k + 2 - p - q)) := by
    by_cases c : p ≤ i ∧ q ≤ j + 1
    · congr 2
      rw [show (μ 0 * μb 1 ^ f : Spin) = mo3 1 0 f by simp [mo3], mo3_mul]; congr 1 <;> omega
    · rcases not_and_or.1 c with c | c <;> rw [Nat.descFactorial_of_lt (not_le.1 c)] <;> simp
  have y : ((i + 1).descFactorial p * j.descFactorial q : ℂ) * m (mo3 (i + 1 - p) (j - q) (i + 1 + j - p - q) * (μ 1 * μb 1 ^ f)) =
      (i + 1).descFactorial p * j.descFactorial q * m (mo3 (i + 1 - p) (j + 1 - q) (k + 2 - p - q)) := by
    by_cases c : p ≤ i + 1 ∧ q ≤ j
    · congr 2
      rw [show (μ 1 * μb 1 ^ f : Spin) = mo3 0 1 f by simp [mo3], mo3_mul]; congr 1 <;> omega
    · rcases not_and_or.1 c with c | c <;> rw [Nat.descFactorial_of_lt (not_le.1 c)] <;> simp
  rw [x, y]
  have := Nat.cast_ne_zero (R := ℂ).2 (i + j + 2).factorial_ne_zero
  field_simp; ring

/-! ## Words -/

/-- The integrand is a derivation. -/
def Gf (p q n : ℕ) (u : E4) : Module.End ℂ Alg := (z u 0 ^ p * z u 1 ^ q) • (dcut 0 u • fl 1 n u + (-dcut 1 u) • fl 0 n u)
theorem Gf_apply (p q n u) (ℓ : Alg →ₗ[ℂ] ℂ) (x) :
    ℓ (Gf p q n u x) = z u 0 ^ p * z u 1 ^ q * (dcut 0 u * ℓ (fl 1 n u x) - dcut 1 u * ℓ (fl 0 n u x)) := by
  simp only [Gf, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul]; ring
theorem Gf_mul (p q n u) (x y : Alg) : Gf p q n u (x * y) = x * Gf p q n u y + Gf p q n u x * y := by
  have h : IsDer 1 (Gf p q n u) := (((isDer_der _).smul _).add ((isDer_der _).smul _)).smul _
  simpa using h x y

/-- The integral exists and has the value of the node, in each coordinate. -/
def Ok1 (κ : ℂ) (p q n : ℕ) (x : Alg) : Prop := ∀ ℓ : Alg →ₗ[ℂ] ℂ, Integrable (fun u => ℓ (Gf p q n u x)) ∧ ∫ u, ℓ (Gf p q n u x) = κ * ℓ (vf p q x)

section
variable {p q n : ℕ} {x y : Alg}
theorem Ok1.add (h : Ok1 κ p q n x) (h' : Ok1 κ p q n y) : Ok1 κ p q n (x + y) := fun ℓ => by
  simp only [map_add]
  exact ⟨(h ℓ).1.add (h' ℓ).1, by rw [integral_add (h ℓ).1 (h' ℓ).1, (h ℓ).2, (h' ℓ).2, mul_add]⟩
theorem Ok1.smul (h : Ok1 κ p q n x) (c : ℂ) : Ok1 κ p q n (c • x) := fun ℓ => by
  simp only [map_smul, smul_eq_mul]
  exact ⟨(h ℓ).1.const_mul c, by rw [integral_const_mul, (h ℓ).2]; ring⟩
theorem Ok1.zero : Ok1 κ p q n 0 := fun ℓ => by simp
theorem Ok1.one : Ok1 κ p q n 1 := fun ℓ => by
  have a (u) : Gf p q n u 1 = 0 := by simpa using Gf_mul p q n u 1 1
  have b : vf p q 1 = 0 := by simpa using vf_mul p q 1 1
  simp [a, b]
theorem Ok1.mul (h : Ok1 κ p q n x) (h' : Ok1 κ p q n y) : Ok1 κ p q n (x * y) := fun ℓ => by
  have a := h' (ℓ ∘ₗ .mulLeft ℂ x)
  have b := h (ℓ ∘ₗ .mulRight ℂ y)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at a b
  simp only [Gf_mul, vf_mul, map_add]
  exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, a.2, b.2, mul_add]⟩
end

theorem r0_poly_flow (l : Name) : r0 l.poly = if l.2.2.2 0 = 0 then mo3 (l.2.2.1 0) (l.2.2.1 1) (l.2.2.2 1) else 0 := by
  simp only [Name.poly, Fin.prod_univ_two, map_mul, map_pow, r0_μ, r0_μb0, r0_μb1]
  split_ifs with h
  · rw [h, pow_zero, one_mul, mo3]
  · rw [zero_pow h]; simp

theorem ok_letter (C : Cut) (s : Sph κ) (pp : PropPlus) {p q b n : ℕ} (h : b + 4 ≤ n + 2 * (p + q)) (l : Name) (g : l.Good) (w : l.wt ≤ b) :
    Ok1 κ p q n (red l.letter) := by
  obtain ⟨t, c, i, k⟩ := l
  have r := r0_poly_flow (t, c, i, k)
  simp only [Name.wt, Fin.sum_univ_two] at w
  simp only [Name.Good, Fin.sum_univ_two] at g
  dsimp only at r
  fin_cases t
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at g r ⊢
    rw [letter_lam, red_lam, r]
    split_ifs with h0
    · intro ℓ
      have := letter C s pp (p := p) (q := q) (n := n) (i := i 0) (j := i 1) (k := k 1) (e := 3) (f := 0) (by omega) (by omega) (by omega)
          (ℓ ∘ₗ lamL c)
      simpa only [Gf_apply, fl_lam, vf_lam] using this
    · rw [lam_zero]; exact .zero
  · change Ok1 κ p q n (red (lamb c _)); rw [red_lamb]; exact .zero
  · change Ok1 κ p q n (red (Ff c _)); rw [red_Ff]; exact .zero
  · simp only [Fin.reduceFinMk, Matrix.cons_val] at g r ⊢
    rw [letter_Fbar, red_Fbar, r]
    split_ifs with h0
    · intro ℓ
      have := letter C s pp (p := p) (q := q) (n := n) (i := i 0) (j := i 1) (k := k 1) (e := 0) (f := 3) (by omega) (by omega) (by omega)
          (ℓ ∘ₗ FbarL c)
      simpa only [Gf_apply, fl_Fbar, vf_Fbar] using this
    · rw [Fbar_zero]; exact .zero

theorem ok_word (C : Cut) (s : Sph κ) (pp : PropPlus) {p q b n : ℕ} (h : b + 4 ≤ n + 2 * (p + q)) (L : List Name) (g : ∀ l ∈ L, l.Good)
    (w : wt L ≤ b) :
    Ok1 κ p q n (red (word L)) := by
  induction L with
  | nil => simpa [word] using Ok1.one
  | cons l L ih =>
    have e : wt (l :: L) = l.wt + wt L := by simp [wt]
    rw [show word (l :: L) = l.letter * word L by simp [word], map_mul]
    exact (ok_letter C s pp h l (g l (by simp)) (by omega)).mul (ih (fun l hl => g l (by simp [hl])) (by omega))

/-- **The node `Flow`.** -/
theorem flow (sr : Sphere) (pp : PropPlus) : Flow := by
  obtain ⟨κ, κ0, s⟩ := sph_of sr
  refine ⟨κ, κ0, fun p q b n h x hx e ℓ => ?_⟩
  have : Ok1 κ p q n (red x) := by
    clear e
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨L, hL, rfl⟩ := hx; exact ok_word cut' s pp h L hL.1 hL.2
    | zero => rw [map_zero]; exact .zero
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul c x _ hx => rw [map_smul]; exact hx.smul c
  rw [e] at this
  simpa only [Gf_apply] using (this ℓ).2

example : Sphere → PropPlus → Flow := flow

end Recon.Free
#print axioms Recon.Free.flow
