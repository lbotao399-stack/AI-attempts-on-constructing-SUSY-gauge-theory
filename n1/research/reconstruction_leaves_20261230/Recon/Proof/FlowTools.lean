import Recon.Proof.ProductTools

/-!
# Tools for the integrals `Flow` and `FlowK`

* `mo3 i j k = μ₀^i μ₁^j μ̄₊^k` and `t0_eq`: the Taylor polynomial at `μ̄_- = 0` as a sum of `z₀^c z₁^d / (c! d!)` times `mo3 c d (c + d)`.
* `Sph κ`: the formula of `Sphere`. `kern`: its integrand. `kern_int`: it is integrable.
* `one_t0`, `two_t0`: the integral of the kernel times a function that is linear (bilinear) in the Taylor polynomial.
* `ct_mo`: the contractions that occur.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

def mo3 (i j k : ℕ) : Spin := μ 0 ^ i * μ 1 ^ j * μb 1 ^ k
theorem mo3_mul (i j k i' j' k') : mo3 i j k * mo3 i' j' k' = mo3 (i + i') (j + j') (k + k') := by simp only [mo3, pow_add]; ring

/-- The pairs of exponents up to the order `n`. -/
def idx (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range (n + 1)).biUnion Finset.antidiagonal
theorem mem_idx {n : ℕ} {a : ℕ × ℕ} : a ∈ idx n ↔ a.1 + a.2 ≤ n := by simp [idx, Nat.lt_succ_iff]

/-- The coefficient of `z₀^c z₁^d` in the Taylor polynomial. -/
def te (a : ℕ × ℕ) : Spin := ((a.1.factorial : ℂ)⁻¹ * (a.2.factorial : ℂ)⁻¹) • mo3 a.1 a.2 (a.1 + a.2)
theorem te_zero : te (0, 0) = 1 := by simp [te, mo3]

theorem t0_eq (n : ℕ) (u : E4) : t0 n u = ∑ a ∈ idx n, (z u 0 ^ a.1 * z u 1 ^ a.2) • te a := by
  rw [idx, Finset.sum_biUnion fun i _ j _ h => Finset.disjoint_left.2 fun a ha hb => h
      ((Finset.mem_antidiagonal.1 ha).symm.trans (Finset.mem_antidiagonal.1 hb))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(Commute.all _ _).add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mem_antidiagonal.1 ha]
  have h : ((a.1 + a.2).factorial : ℂ)⁻¹ * (a.1 + a.2).choose a.1 = (a.1.factorial : ℂ)⁻¹ * (a.2.factorial : ℂ)⁻¹ := by
    have := Nat.add_choose_mul_factorial_mul_factorial a.1 a.2
    have e : ((a.1 + a.2).choose a.1 : ℂ) * a.1.factorial * a.2.factorial = (a.1 + a.2).factorial := by
      rw [Nat.choose_symm_add]; exact_mod_cast this
    have f (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have g : ((a.1 + a.2).choose a.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    rw [← e, mul_inv, mul_inv, mul_right_comm, mul_right_comm _ (_⁻¹), inv_mul_cancel₀ g, one_mul]
  rw [te, smul_smul, ← h, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, mo3]
  simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]; ring

/-! ## The kernel -/

/-- The combination `dcut₀ z̄₁ - dcut₁ z̄₀`. -/
def shl (u : E4) : ℂ := dcut 0 u * starRingEnd ℂ (z u 1) - dcut 1 u * starRingEnd ℂ (z u 0)
/-- The integrand of `Sphere`. -/
def kern (a b i j : ℕ) (u : E4) : ℂ :=
  z u 0 ^ a * z u 1 ^ b * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) * shl u / ((‖u‖ : ℂ) ^ 2) ^ (i + j + 2)
/-- The formula of `Sphere` with the constant `κ`. -/
def Sph (κ : ℂ) : Prop := ∀ a b i j : ℕ, ∫ u, kern a b i j u = if a = i ∧ b = j then κ * (i.factorial * j.factorial / (i + j + 1).factorial) else 0

theorem sph_of (s : Sphere) : ∃ κ : ℂ, κ ≠ 0 ∧ Sph κ := s

theorem kern_int (C : Cut) (a b i j : ℕ) : Integrable (kern a b i j) := by
  have h (β : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : E4 => z u 0 ^ a * z u 1 ^ b * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) *
      starRingEnd ℂ (z u β) * (((‖u‖ : ℂ) ^ 2) ^ (i + j + 2))⁻¹) {0}ᶜ :=
    ((((((z_smooth 0).pow a).mul ((z_smooth 1).pow b)).mul (((conj_smooth 0).pow i).mul ((conj_smooth 1).pow j))).mul
        (conj_smooth β)).contDiffOn).mul
      ((normSq_smooth.pow _).contDiffOn.inv fun u hu => pow_ne_zero _ (normSq_ne hu))
  refine ((dcut_mul_integrable C 0 (h 1)).sub (dcut_mul_integrable C 1 (h 0))).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply, kern, shl, div_eq_mul_inv]; ring

theorem kern_mul (a b p q i j : ℕ) (u : E4) : z u 0 ^ a * z u 1 ^ b * kern p q i j u = kern (p + a) (q + b) i j u := by
  simp only [kern, pow_add]; ring

variable {κ : ℂ}

/-- The kernel times a function that is linear in the Taylor polynomial. -/
theorem one_t0 (C : Cut) (s : Sph κ) (p q i j n : ℕ) (h : i + j ≤ n + p + q) (m : Spin →ₗ[ℂ] ℂ) :
    Integrable (fun u => kern p q i j u * m (t0 n u)) ∧ ∫ u, kern p q i j u * m (t0 n u) =
      κ / (i + j + 1).factorial * (i.descFactorial p * j.descFactorial q * m (mo3 (i - p) (j - q) (i + j - p - q))) := by
  have e : (fun u => kern p q i j u * m (t0 n u)) = fun u => ∑ a ∈ idx n, kern (p + a.1) (q + a.2) i j u * m (te a) := by
    funext u
    rw [t0_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, ← kern_mul]; ring
  rw [e]
  refine ⟨integrable_finset_sum _ fun a _ => (kern_int C _ _ _ _).mul_const _, ?_⟩
  rw [integral_finset_sum _ fun a _ => (kern_int C _ _ _ _).mul_const _]
  simp only [integral_mul_const, s _ _ _ _]
  by_cases hp : p ≤ i ∧ q ≤ j
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hp.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp.2
    rw [Finset.sum_eq_single (c, d) (fun a _ ha => ?_) (fun hn => absurd (mem_idx.2 (by dsimp only; omega)) hn)]
    · have f (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have g (p c : ℕ) : ((p + c).factorial : ℂ) = c.factorial * (p + c).descFactorial p := by
        have := Nat.factorial_mul_descFactorial (Nat.le_add_right p c)
        rw [Nat.add_sub_cancel_left] at this; exact_mod_cast this.symm
      rw [if_pos ⟨rfl, rfl⟩, te, map_smul, smul_eq_mul, g p c, g q d, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        show p + c + (q + d) - p - q = c + d by omega]
      have := f c; have := f d; have := f (p + c + (q + d) + 1)
      field_simp; ring
    · rw [if_neg, zero_mul]
      rintro ⟨h₁, h₂⟩
      exact ha (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  · have z : (i.descFactorial p * j.descFactorial q : ℂ) = 0 := by
      rcases not_and_or.1 hp with h | h
      · rw [Nat.descFactorial_of_lt (not_le.1 h)]; simp
      · rw [Nat.descFactorial_of_lt (not_le.1 h)]; simp
    rw [z, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨h₁, h₂⟩
    exact hp ⟨by omega, by omega⟩

/-- The kernel with `z₀^i z₁^j` times a function that is bilinear in the Taylor polynomial: only the order zero contributes. -/
theorem two_t0 (C : Cut) (s : Sph κ) (i j n : ℕ) (m : Spin →ₗ[ℂ] Spin →ₗ[ℂ] ℂ) :
    Integrable (fun u => kern i j i j u * m (t0 n u) (t0 n u)) ∧ ∫ u, kern i j i j u * m (t0 n u) (t0 n u) =
      κ * (i.factorial * j.factorial / (i + j + 1).factorial) * m 1 1 := by
  have e : (fun u => kern i j i j u * m (t0 n u) (t0 n u)) =
      fun u => ∑ a ∈ idx n, ∑ b ∈ idx n, kern (i + (a.1 + b.1)) (j + (a.2 + b.2)) i j u * m (te a) (te b) := by
    funext u
    rw [t0_eq, map_sum m, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← kern_mul, pow_add, pow_add]; ring
  have hi (a : ℕ × ℕ) : Integrable fun u => ∑ b ∈ idx n, kern (i + (a.1 + b.1)) (j + (a.2 + b.2)) i j u * m (te a) (te b) :=
    integrable_finset_sum _ fun b _ => (kern_int C _ _ _ _).mul_const _
  have o : ((0, 0) : ℕ × ℕ) ∈ idx n := mem_idx.2 (Nat.zero_le _)
  rw [e]
  refine ⟨integrable_finset_sum _ fun a _ => hi a, ?_⟩
  rw [integral_finset_sum _ fun a _ => hi a, Finset.sum_eq_single (0, 0) (fun a _ ha => ?_) (fun h => absurd o h)]
  · rw [integral_finset_sum _ fun b _ => (kern_int C _ _ _ _).mul_const _, Finset.sum_eq_single (0, 0) (fun b _ hb => ?_) (fun h => absurd o h)]
    · rw [integral_mul_const, s, if_pos (by simp), te_zero]
    · rw [integral_mul_const, s, if_neg, zero_mul]
      rintro ⟨h₁, h₂⟩
      exact hb (Prod.ext (by dsimp only at *; omega) (by dsimp only at *; omega))
  · rw [integral_finset_sum _ fun b _ => (kern_int C _ _ _ _).mul_const _]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [integral_mul_const, s, if_neg, zero_mul]
    rintro ⟨h₁, h₂⟩
    exact ha (Prod.ext (by dsimp only at *; omega) (by dsimp only at *; omega))

/-! ## The contractions -/

theorem flip_mo3 (i j k : ℕ) : FreeModel.flip (mo3 i j k) = ((-1) ^ (i + j) : ℂ) • mo3 i j k := by
  have h (α) : FreeModel.flip (μ α) = -μ α := by simp [FreeModel.flip]
  have h' : FreeModel.flip (μb 1) = μb 1 := by simp [FreeModel.flip]
  simp only [mo3, map_mul, map_pow, h, h', MvPolynomial.smul_eq_C_mul, map_neg, map_one]
  rw [neg_pow (μ 0), neg_pow (μ 1), pow_add]; ring

/-- The contraction of `μ_α μ_β μ̄₊^e` with `μ₀^i μ₁^j μ̄₊^k`. -/
theorem ct_mo (pp : PropPlus) (u : E4) (α β : Fin 2) {i j k e : ℕ} (h : e + k = i + j + 2) : ct u (μ α * (μ β * μb 1 ^ e)) (mo3 i j k) =
    (i + j + 2).factorial * (starRingEnd ℂ (z u α) * starRingEnd ℂ (z u β) * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j)) /
      ((‖u‖ : ℂ) ^ 2) ^ (i + j + 3) := by
  have key (a b : ℕ) (hab : a + b = i + j + 2) (e' : μ α * (μ β * μb 1 ^ e) * mo3 i j k = μ 0 ^ a * μ 1 ^ b * μb 1 ^ (a + b)) :
      ct u (μ α * (μ β * μb 1 ^ e)) (mo3 i j k) =
        (i + j + 2).factorial * (starRingEnd ℂ (z u 0) ^ a * starRingEnd ℂ (z u 1) ^ b) / ((‖u‖ : ℂ) ^ 2) ^ (i + j + 3) := by
    have s : ((-1 : ℂ) ^ (i + j)) * (-1) ^ (i + j + 2) = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨i + j + 1, by ring⟩
    rw [ct_apply, flip_mo3, mul_smul_comm, map_smul, e', pp, hab, smul_eq_mul]
    linear_combination ((i + j + 2).factorial * (starRingEnd ℂ (z u 0) ^ a * starRingEnd ℂ (z u 1) ^ b) / ((‖u‖ : ℂ) ^ 2) ^ (i + j + 3)) * s
  have pw : (μb 1 : Spin) ^ (i + j + 2) = μb 1 ^ e * μb 1 ^ k := by rw [← pow_add, h]
  fin_cases α <;> fin_cases β
  · rw [key (i + 2) j (by ring) (by rw [show i + 2 + j = i + j + 2 by ring, pw, mo3]; simp only [Fin.zero_eta]; ring)]
    simp only [Fin.zero_eta]; ring
  · rw [key (i + 1) (j + 1) (by ring) (by rw [show i + 1 + (j + 1) = i + j + 2 by ring, pw, mo3]; simp only [Fin.zero_eta, Fin.mk_one]; ring)]
    simp only [Fin.zero_eta, Fin.mk_one]; ring
  · rw [key (i + 1) (j + 1) (by ring) (by rw [show i + 1 + (j + 1) = i + j + 2 by ring, pw, mo3]; simp only [Fin.zero_eta, Fin.mk_one]; ring)]
    simp only [Fin.zero_eta, Fin.mk_one]; ring
  · rw [key i (j + 2) (by ring) (by rw [show i + (j + 2) = i + j + 2 by ring, pw, mo3]; simp only [Fin.mk_one]; ring)]
    simp only [Fin.mk_one]; ring

end Recon.Free
