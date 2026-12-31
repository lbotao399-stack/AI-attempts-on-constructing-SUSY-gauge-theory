import TargetReconstruction.FluxInputs.LatticeGeometry
import TargetReconstruction.FluxInputs.LatticeEnergy

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}

variable {g : Test} {t : ℝ → ℝ} {c : X → ℝ} {q : Z → ℝ} {A ρ : ℝ} {k N : ℕ}

def main (c : X → ℝ) (g : Test) (m : Z) := (c (pt m) : ℂ) • tr m g

def rem (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c) (m : Z) :=
  tr m (piece sg hc m)

/-- A sufficiently large summation box contains all active sites and their neighbours. -/
theorem box_exists (sc : HasCompactSupport c) (sq : (Function.support q).Finite) (N : ℕ) :
    ∃ l : ℕ, (∀ y, c y ≠ 0 → ‖y‖ ≤ l) ∧ (∀ m, c (pt m) ≠ 0 → near N m ⊆ box l) ∧
      Function.support (fun m => q m^2) ⊆ (box l : Set Z) := by
  obtain ⟨r,_,hr⟩ := radius sc
  obtain ⟨s,hs⟩ := (sq.image pt).isBounded.exists_norm_le
  obtain ⟨l,hl⟩ := exists_nat_ge (max (r+N) s)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  refine ⟨l,fun y hy => (hr _ (subset_tsupport _ hy)).trans (by linarith),?_,?_⟩
  · intro m hm n hn
    rw [mem_near] at hn
    rw [mem_box]
    linarith [hr _ (subset_tsupport _ hm), norm_sub_norm_le (pt n) (pt m)]
  · intro m hm
    have e : q m ≠ 0 := fun h => hm (by simp [h])
    exact mem_box.mpr ((hs _ ⟨m,e,rfl⟩).trans h2)

/-- Partitioning the test gives the sampled values plus the cell remainders. -/
theorem decompose (hg : ∀ x, g x = ↑(t (x 3) * χ (space x)))
    (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c)
    {h : Test} (hh : ∀ x, h x = (t (x 3) : ℂ) * (c (space x) : ℂ))
    {l : ℕ} (hl : ∀ y, c y ≠ 0 → ‖y‖ ≤ l) :
    h = (∑ m ∈ box l, main c g m) + ∑ m ∈ box l, rem sg hc m := by
  ext x
  rw [add_apply, sum_eval, sum_eval, ← Finset.sum_add_distrib]
  have e (m : Z) : main c g m x + rem sg hc m x = (c (space x) : ℂ) * tr m g x := by
    simp only [main, rem, tr, SchwartzMap.compSubConstCLM_apply, smul_apply,
      piece_eval, osc, map_sub, space_in, sub_add_cancel, Complex.real_smul, ofReal_sub, smul_eq_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, ← sum_eval, sum_eval_tr hg, hh]
  by_cases hz : c (space x) = 0
  · simp [hz]
  rw [unity (hl _ hz), mul_one, mul_comm]

/-- The real part of the kernel is symmetric. -/
theorem symmetry (W : Wightman o T) (Ω : T.domain) (J : V) (f g : Test) :
    (K W Ω J g f).re = (K W Ω J f g).re := by rw [← herm W, conj_re]

/-- Each active row of the sampled kernel sums to the real variation number. -/
theorem row (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (J : V)
    {z : ℂ} (htot : ∑ d ∈ box N, K W Ω J (tr d g) g = z)
    (hf : ∀ m n, n ∉ near N m → K W Ω J (tr m g) (tr n g) = 0)
    (s : Finset Z) (m : Z) (h : near N m ⊆ s) :
    ∑ n ∈ s, (K W Ω J (tr m g) (tr n g)).re = z.re := by
  rw [← Finset.sum_subset h (fun n _ hn => by rw [hf m n hn, zero_re]),
    near, Finset.sum_image (add_left_injective m).injOn, ← htot, re_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [symmetry W, shift_K W hΩ]

/-- The derivative bound controls the squared difference error for every pair of cells. -/
theorem pair_error (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (J : V)
    (hf : ∀ m n, n ∉ near N m → K W Ω J (tr m g) (tr n g) = 0)
    (hc : ContDiff ℝ ∞ c) (ha : 0 ≤ A) (hn : (N : ℝ) ≤ A)
    (hk : 1 ≤ k) (h : Bound c q A k) (m n : Z) :
    -(K W Ω J (tr m g) (tr n g)).re * (c (pt n) - c (pt m))^2 ≤
      err N (size o T Ω J g * A^2) q m n := by
  unfold err
  split
  · rename_i e
    have a := cross W Ω J (tr m g) (tr n g)
    rw [tr_size W hΩ, tr_size W hΩ] at a
    have b := h.change hc ha hk m _ ((mem_near.mp e).trans hn)
    have d := pow_le_pow_left₀ (norm_nonneg _) b 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at d
    have u := neg_le_abs (K W Ω J (tr m g) (tr n g)).re
    have v : 0 ≤ size o T Ω J g := by unfold size; positivity
    rw [mul_assoc, mul_comm (A^2)]
    exact mul_le_mul (by linarith only [u,a]) d (sq_nonneg _) v
  · rename_i e; simp [hf m n e]

/-- The main sum satisfies the volume estimate with a uniform derivative error. -/
theorem main_bound (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (hj : o.par J = -J)
    (hg : ∀ x, g x = conj (g x)) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ ρ) (hn : 4*ρ ≤ N)
    {z : ℂ} (htot : ∑ d ∈ box N, K W Ω J (tr d g) g = z)
    (hc : ContDiff ℝ ∞ c) (ha : 0 ≤ A) (hn' : (N : ℝ) ≤ A)
    (hk : 1 ≤ k) (h : Bound c q A k) (s : Finset Z)
    (hs : ∀ m, c (pt m) ≠ 0 → near N m ⊆ s) :
    size o T Ω J (∑ m ∈ s, main c g m) ≤
      z.re * ∑ m ∈ s, c (pt m)^2 +
        (box N).card * (size o T Ω J g * A^2) * ∑ m ∈ s, q m^2 := by
  have r (m : Z) (x : Space) : tr m g x = conj (tr m g x) := hg _
  have hf (m n : Z) (e : n ∉ near N m) :=
    local_zero W Ω hj (r m) (r n) (far hn bg bg e)
  rw [double W]
  simp only [main, weight]
  exact volume_le s N (fun m n => (K W Ω J (tr m g) (tr n g)).re) (fun m => c (pt m)) q z.re
    (by unfold size; positivity) (fun _ _ => symmetry W _ _ _ _)
    (fun m _ e => row W hΩ J htot hf s m (hs m e)) (pair_error W hΩ J hf hc ha hn' hk h)

/-- The local diagonal estimates give a bound for the sum of the remainders. -/
theorem rem_bound (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (hj : o.par J = -J)
    (hg : ∀ x, g x = conj (g x)) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ ρ) (hn : 4*ρ ≤ N)
    (sg : HasCompactSupport g) (hc : ContDiff ℝ ∞ c)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ m, size o T Ω J (piece sg hc m) ≤ B * q m ^ 2)
    (s : Finset Z) : size o T Ω J (∑ m ∈ s, rem sg hc m) ≤
      (box N).card * B * ∑ m ∈ s, q m ^ 2 := by
  have r (m : Z) (x : Space) : rem sg hc m x = conj (rem sg hc m x) := by
    simp only [rem, tr, SchwartzMap.compSubConstCLM_apply, piece_eval, Complex.real_smul,
      map_mul, conj_ofReal, ← hg]
  have b (m : Z) (x : Space) (hx : x ∈ tsupport (piece sg hc m)) :=
    bg x (piece_supp sg hc m hx)
  rw [double W]
  refine remainder_le s N _ q hB (fun _ _ => symmetry W _ _ _ _) ?_ ?_
  · intro m n e
    rw [local_zero W Ω hj (r m) (r n) (far hn (b m) (b n) e), zero_re]
  · intro m n
    refine (le_abs_self _).trans ((cross W Ω J _ _).trans ?_)
    rw [rem, rem, tr_size W hΩ, tr_size W hΩ]
    exact div_le_div_of_nonneg_right (add_le_add (hb m) (hb n)) (by norm_num)

end
end TargetReconstruction.Flux.Lattice

