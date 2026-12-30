import Recon.Stmt.Free
import Recon.Proof.TableTools
import Recon.Proof.FlowTools
import Recon.Proof.OpeStable

/-!
# The shell of `p₁S⁰` around `tr F̄₊₊²` with `g = z₀z₁`

`e₀ = Σ_c (λ_c(μ₁²μ̄₊) λ_c(μ₀) - λ_c(μ₀μ₁μ̄₊) λ_c(μ₁))` is a multiple of `p₁S⁰`, and `v₀ = Σ_c F̄_c(μ̄₊²)²`. Up to the weight `7` the free product
`(Q⁰_α e₀)(u) v₀(0)` has only the terms with one contraction and no derivative. The integral over the shell is `-2κ Σ_c λ_c(μ₁) F̄_c(μ̄₊²)`.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tab


/-- `μ̄₊²`. -/
def s2 : Spin := μb 1 ^ 2
def v₀ : Alg := tw 3 3 s2 s2
def e₀ : Alg := tw 0 0 (μ 1 ^ 2 * μb 1) (μ 0) - tw 0 0 (μ 0 * μ 1 * μb 1) (μ 1)

theorem Q_two (α p q) : Q α (tw 0 0 p q) = tw 2 0 (μ α * p) q - tw 2 0 (μ α * q) p := by
  simp only [tw, lt0, lt2, map_sum, Q_mul, Q_lam, par_lam, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : Ff c (μ α * q) * lam c p = lam c p * Ff c (μ α * q) := ev_od _ _
  rw [this]; noncomm_ring

theorem cE_v₀ (u c p) : cE u (l₁ c p) v₀ = (-2 * ct u p s2) • Fbar c s2 := by
  simp only [v₀, tw, lt3, map_sum, cE_mul, cE_Ff_Fbar]
  rw [Finset.sum_eq_single c (fun b _ h => by simp [h.symm]) (fun h => absurd (Finset.mem_univ c) h), if_pos rfl, ← Algebra.commutes,
    ← Algebra.smul_def, ← add_smul]
  congr 1; ring
theorem cO_v₀ (u c p) : cO u (l₁ c p) v₀ = 0 := by simp [v₀, tw, lt3, cO_mul]

theorem ope_term (n u c p q) : ope n u (Ff c p * lam c q) v₀ =
    Ff c (tay n u * p) * (lam c (tay n u * q) * v₀) + (-2 * ct u p s2) • (lam c (tay n u * q) * Fbar c s2) := by
  have a (V : Alg) : ope n u (lam c q) V = lam c (tay n u * q) * V + cO u (l₁ c q) V := by
    have := ope_lam n u 1 V c q
    rwa [mul_one, ope_one, map_one, ope_one] at this
  rw [ope_Ff, a, a, cO_v₀, add_zero, cE_v₀]
  have : cO u (l₁ c q) ((-2 * ct u p s2) • Fbar c s2) = 0 := by rw [map_smul, cO_Fbar, smul_zero]
  rw [this, add_zero, mul_smul_comm]

/-! ## Weights -/

theorem tay_zero (u) : tay 0 u = 1 := by simp [tay]
theorem lam_tay (n u c) {k : ℕ} {q : Spin} (h : q ∈ Bi (k + 1) k) :
    lam c (tay n u * q) ∈ Wd Set.univ ∧ lam c (tay n u * q) - lam c q ∈ Wd (Set.Ioi 4) := by
  obtain ⟨a, b⟩ := tay_wd u h (by omega) (lamL c) fun k q hq => lam_mem c hq (by ring) (by simp; ring)
  refine ⟨a n, ?_⟩
  have := b 0 n (Nat.zero_le n)
  rwa [tay_zero, one_mul] at this
theorem Ff_tay (n u c) {k : ℕ} {q : Spin} (h : q ∈ Bi (k + 2) k) : Ff c (tay n u * q) ∈ Wd Set.univ :=
  (tay_wd u h (by omega) (FfL c) fun k q hq => Ff_mem c hq (by ring) (by simp; ring)).1 n
theorem s2_mem (c) : Fbar c s2 ∈ Wd {4} :=
  Fbar_mem (a := 0) (b := 2) c (bi_cast (bi_pow (bi_μb 1) 2) rfl rfl) rfl rfl
theorem v₀_mem : v₀ ∈ Wd {8} :=
  show ∑ c, Fbar c s2 * Fbar c s2 ∈ Wd {8} from Submodule.sum_mem _ fun c _ => mul_mem (S := {4}) (S' := {4}) (S'' := {8}) (by rintro _ rfl _ rfl; rfl) (s2_mem c) (s2_mem c)
theorem hi7 {x : Alg} (h : x ∈ Wd (Set.Ioi 7)) : pr 7 x = 0 := pr_hi (by rw [hi_eq]; exact Wd_mono Set.subset_union_right h)

/-- One contraction, up to the weight `7`. -/
theorem pr_ope (n u) {j k : ℕ} {p q : Spin} (hp : p ∈ Bi (j + 2) j) (hq : q ∈ Bi (k + 1) k) :
    pr 7 (ope n u (tw 2 0 p q) v₀) = (-2 * ct u p s2) • pr 7 (tw 0 3 q s2) := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  refine hi7 ?_
  have e : ope n u (tw 2 0 p q) v₀ - (-2 * ct u p s2) • tw 0 3 q s2 = ∑ c, (Ff c (tay n u * p) * (lam c (tay n u * q) * v₀) +
      (-2 * ct u p s2) • ((lam c (tay n u * q) - lam c q) * Fbar c s2)) := by
    simp only [tw, lt0, lt2, lt3, map_sum, LinearMap.sum_apply, ope_term, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sub_mul, smul_sub]; abel
  rw [e]
  refine sum_mem fun c _ => add_mem ?_ (Submodule.smul_mem _ _ ?_)
  · exact mul_mem (S := Set.univ) (S' := Set.Ioi 7) (fun a _ b hb => Nat.lt_add_left a hb) (Ff_tay n u c hp)
      (mul_mem (S := Set.univ) (S' := {8}) (by rintro a _ _ rfl; exact Nat.lt_add_left a (by norm_num)) (lam_tay n u c hq).1 v₀_mem)
  · refine mul_mem (S := Set.Ioi 4) (S' := {4}) ?_ (lam_tay n u c hq).2 (s2_mem c)
    rintro a ha _ rfl; simp only [Set.mem_Ioi] at ha ⊢; omega

theorem pr_five {q : Spin} (hq : q ∈ Bi 2 1) : pr 7 (tw 0 3 q s2) = 0 :=
  hi7 (sum_mem fun c _ => mul_mem (S := {5}) (S' := {4}) (by rintro _ rfl _ rfl; norm_num) (lam_mem (a := 2) (b := 1) c hq rfl rfl) (s2_mem c))

/-- `Σ_c λ_c(μ_β) F̄_c(μ̄₊²)`. -/
def P (β : Fin 2) : E 7 := pr 7 (tw 0 3 (μ β) s2)

theorem pr_e₀ (n u α) : pr 7 (ope n u (Q α e₀) v₀) =
    (-2 * ct u (μ α * (μ 1 ^ 2 * μb 1)) s2) • P 0 + (2 * ct u (μ α * (μ 0 * μ 1 * μb 1)) s2) • P 1 := by
  have m (β) : μ β ∈ Bi (0 + 1) 0 := bi_μ β
  have a : μ 1 ^ 2 * μb 1 ∈ Bi (1 + 1) 1 := bi_cast (bi_mul (bi_pow (bi_μ 1) 2) (bi_μb 1)) (by simp) (by simp)
  have b : μ 0 * μ 1 * μb 1 ∈ Bi (1 + 1) 1 := bi_cast (bi_mul (bi_mul (bi_μ 0) (bi_μ 1)) (bi_μb 1)) (by simp) (by simp)
  have c {q} (h : q ∈ Bi (1 + 1) 1) : μ α * q ∈ Bi (1 + 2) 1 := bi_cast (bi_mul (bi_μ α) h) (by simp) (by simp)
  have d (β) : μ α * μ β ∈ Bi (0 + 2) 0 := bi_cast (bi_mul (bi_μ α) (bi_μ β)) (by simp) (by simp)
  rw [e₀, map_sub, Q_two, Q_two]
  simp only [map_sub, LinearMap.sub_apply]
  rw [pr_ope n u (c a) (m 0), pr_ope n u (d 0) a, pr_ope n u (c b) (m 1), pr_ope n u (d 1) b, pr_five a, pr_five b, P, P]
  module

/-! ## The integral -/

theorem ct_e (pp : PropPlus) (u : E4) (α : Fin 2) (β : Fin 2) : ct u (μ α * (μ β * μ 1 * μb 1)) s2 =
    -6 * (starRingEnd ℂ (z u α) * starRingEnd ℂ (z u β) * starRingEnd ℂ (z u 1)) / ((‖u‖ : ℂ) ^ 2) ^ 4 := by
  have f : FreeModel.flip s2 = μb 1 ^ 2 := by simp [s2, FreeModel.flip]
  have key (i j : ℕ) (h : i + j = 3) (e : μ α * (μ β * μ 1 * μb 1) * μb 1 ^ 2 = μ 0 ^ i * μ 1 ^ j * μb 1 ^ (i + j)) :
      ct u (μ α * (μ β * μ 1 * μb 1)) s2 = -6 * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) / ((‖u‖ : ℂ) ^ 2) ^ 4 := by
    rw [ct_apply, f, e, pp, h]; norm_num [Nat.factorial]
  fin_cases α <;> fin_cases β
  · rw [key 2 1 rfl (by simp only [Fin.zero_eta]; ring)]; simp only [Fin.zero_eta]; ring
  · rw [key 1 2 rfl (by simp only [Fin.zero_eta, Fin.mk_one]; ring)]; simp only [Fin.zero_eta, Fin.mk_one]; ring
  · rw [key 1 2 rfl (by simp only [Fin.zero_eta, Fin.mk_one]; ring)]; simp only [Fin.zero_eta, Fin.mk_one]; ring
  · rw [key 0 3 rfl (by simp only [Fin.mk_one]; ring)]; simp only [Fin.mk_one]; ring

/-- **The bracket.** -/
theorem bracket_e₀ (int : Integral) (C : Cut) (pp : PropPlus) {κ : ℂ} (s : Sph κ) (e w : E 8) (he : inc 8 e = e₀) (hw : inc 8 w = v₀) :
    bracket (.X 0 * .X 1) 8 8 7 e w = (-2 * κ) • P 1 := by
  refine sub_eq_zero.1 (Sl2.dual_zero fun ℓ => ?_)
  rw [map_sub, sub_eq_zero, (int _ 8 8 7 e w ℓ).2]
  have k (u) : ℓ (shell (.X 0 * .X 1) 8 8 7 u e w) = 12 * ℓ (P 0) * kern 1 1 0 2 u + -12 * ℓ (P 1) * kern 1 1 1 1 u := by
    change ℓ ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).eval (z u) •
      pr 7 (dcut 0 u • ope 7 u (Q 1 (inc 8 e)) (inc 8 w) - dcut 1 u • ope 7 u (Q 0 (inc 8 e)) (inc 8 w))) = _
    rw [he, hw]
    simp only [map_smul, map_sub, map_add, pr_e₀, smul_eq_mul, map_mul, MvPolynomial.eval_X, pow_two (μ 1), ct_e pp, kern, shl]
    ring
  simp only [k]
  rw [integral_add ((kern_int C ..).const_mul _) ((kern_int C ..).const_mul _), integral_const_mul, integral_const_mul, s, s, map_smul, smul_eq_mul]
  norm_num [Nat.factorial]; ring

end Recon.Free.Tab
