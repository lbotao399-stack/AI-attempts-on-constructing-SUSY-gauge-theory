import Recon.Stmt.Free
import Recon.Proof.WordTools
import Recon.Proof.OpeTools

/-!
# The node `OpeStable`: the free product of invariant polynomials is an invariant polynomial

* `Step`: what the recursion of `ope` needs of a first letter; `step_letter` proves it for every good letter. The bound for the difference of two
  Taylor polynomials is used in `Taylor.lean`.
* `ope_wd`: good letters. `ope_colour`: the gauge group acts on both factors.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Good letters -/

theorem num_wd (r : ℂ) : algebraMap ℂ Alg r ∈ Wd Set.univ := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (one_mem trivial)
theorem mul_univ {x y : Alg} (hx : x ∈ Wd Set.univ) (hy : y ∈ Wd Set.univ) : x * y ∈ Wd Set.univ :=
  mul_mem (S := Set.univ) (S' := Set.univ) (S'' := Set.univ) (fun _ _ _ _ => trivial) hx hy

/-- A derivation with numbers as values on the letters keeps the polynomials in good letters. -/
theorem der_wd {σ : ℂ} {D : Module.End ℂ Alg} (hD : IsDer σ D) (h : ∀ l : Name, ∃ r, D l.letter = algebraMap ℂ _ r) {V : Alg} (hV : V ∈ Wd Set.univ) :
    D V ∈ Wd Set.univ := by
  refine wd_le (P := (Wd Set.univ).comap D) (fun L hL w => ?_) hV
  clear w
  change D (word L) ∈ Wd Set.univ
  induction L with
  | nil => rw [word_nil, hD.one]; exact zero_mem _
  | cons l L ih =>
    have hL' : ∀ l ∈ L, l.Good := fun l hl => hL l (by simp [hl])
    obtain ⟨r, hr⟩ := h l
    rw [word_cons, hD, hr]
    exact add_mem (mul_univ (wd_sg σ (letter_mem (hL l (by simp)) trivial)) (ih hL')) (mul_univ (num_wd r) (word_mem hL' trivial))

theorem cE_wd (u l) {V : Alg} (hV : V ∈ Wd Set.univ) : cE u l V ∈ Wd Set.univ := by
  refine der_wd (isDer_cE u l) (fun ⟨t, c, i⟩ => ?_) hV
  fin_cases t
  · exact ⟨0, (cE_od _ _ _).trans (map_zero _).symm⟩
  · exact ⟨0, (cE_od _ _ _).trans (map_zero _).symm⟩
  · exact ⟨_, cE_ev _ _ _⟩
  · exact ⟨_, cE_ev _ _ _⟩
theorem cO_wd (u l) {V : Alg} (hV : V ∈ Wd Set.univ) : cO u l V ∈ Wd Set.univ := by
  refine der_wd (isDer_cO u l) (fun ⟨t, c, i⟩ => ?_) hV
  fin_cases t
  · exact ⟨_, cO_od _ _ _⟩
  · exact ⟨_, cO_od _ _ _⟩
  · exact ⟨0, (cO_ev _ _ _).trans (map_zero _).symm⟩
  · exact ⟨0, (cO_ev _ _ _).trans (map_zero _).symm⟩

/-- The recursion of `ope` for the first letter `x`: `Y n` is its Taylor series, `K` its contraction. -/
def Step (u : E4) (x : Alg) : Prop := ∃ (K : Module.End ℂ Alg) (σ : ℂ) (Y : ℕ → Alg),
  (∀ V ∈ Wd Set.univ, K V ∈ Wd Set.univ) ∧ (∀ n, Y n ∈ Wd Set.univ) ∧
  (∀ N n, N ≤ n → Y n - Y N ∈ Wd (Set.Ioi (2 * N + 4))) ∧ ∀ n A V, ope n u (x * A) V = Y n * ope n u A V + ope n u (sg σ A) (K V)

/-- The term of the order `k` of the Taylor polynomial. -/
def tk (u : E4) (k : ℕ) : Spin := .C ((k.factorial : ℂ)⁻¹) * (∑ α, (.C (z u α) * μ α * μb 1 + .C (y u α) * μ α * μb 0)) ^ k
theorem tay_eq (n u) : tay n u = ∑ k ∈ Finset.range (n + 1), tk u k := rfl
theorem tk_bi (u k) : tk u k ∈ Bi k k := by
  refine bi_cast (bi_mul (bi_C _) (bi_pow (Submodule.sum_mem _ fun α _ => add_mem (bi_mul (bi_mul (bi_C _) (bi_μ α)) (bi_μb 1))
    (bi_mul (bi_mul (bi_C _) (bi_μ α)) (bi_μb 0))) k)) (by simp) (by simp)

/-- The Taylor series of a letter `f p` with `p` of the bidegree `(a, b)`. -/
theorem tay_wd (u) {a b : ℕ} {p : Spin} (hp : p ∈ Bi a b) (hab : 1 ≤ a + b) (f : Spin →ₗ[ℂ] Alg)
    (hf : ∀ k q, q ∈ Bi (a + k) (b + k) → f q ∈ Wd {a + b + 2 * k + 2}) :
    (∀ n, f (tay n u * p) ∈ Wd Set.univ) ∧ ∀ N n, N ≤ n → f (tay n u * p) - f (tay N u * p) ∈ Wd (Set.Ioi (2 * N + 4)) := by
  have h k : f (tk u k * p) ∈ Wd {a + b + 2 * k + 2} := hf k _ (bi_cast (bi_mul (tk_bi u k) hp) (add_comm _ _) (add_comm _ _))
  refine ⟨fun n => ?_, fun N n hn => ?_⟩
  · rw [tay_eq, Finset.sum_mul, map_sum]
    exact Submodule.sum_mem _ fun k _ => Wd_mono (Set.subset_univ _) (h k)
  · rw [← map_sub, ← sub_mul, tay_eq, tay_eq, ← Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun k hk => Wd_mono ?_ (h k)
    have := (Finset.mem_Ico.1 hk).1
    simp only [Set.singleton_subset_iff, Set.mem_Ioi]; omega

theorem step_letter (u) {l : Name} (hl : l.Good) : Step u l.letter := by
  refine letter_ind (C := fun _ x => Step u x) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) hl
  · obtain ⟨h, h'⟩ := tay_wd u hp (by omega) (lamL c) fun k q hq => lam_mem c hq (by ring) (by simp; ring)
    exact ⟨_, -1, _, fun V => cO_wd u (l₁ c p), h, h', fun n A V => by rw [← par_eq]; exact ope_lam n u A V c p⟩
  · obtain ⟨h, h'⟩ := tay_wd u hp (by omega) (lambL c) fun k q hq => lamb_mem c hq (by ring) (by simp; ring)
    exact ⟨_, -1, _, fun V => cO_wd u (l₂ c p), h, h', fun n A V => by rw [← par_eq]; exact ope_lamb n u A V c p⟩
  · obtain ⟨h, h'⟩ := tay_wd u hp (by omega) (FfL c) fun k q hq => Ff_mem c hq (by ring) (by simp; ring)
    exact ⟨_, 1, _, fun V => cE_wd u (l₁ c p), h, h', fun n A V => by rw [sg_one]; exact ope_Ff n u A V c p⟩
  · obtain ⟨h, h'⟩ := tay_wd u hp (by omega) (FbarL c) fun k q hq => Fbar_mem c hq (by ring) (by simp; ring)
    exact ⟨_, 1, _, fun V => cE_wd u (l₂ c p), h, h', fun n A V => by rw [sg_one]; exact ope_Fbar n u A V c p⟩

theorem sg_word (σ : ℂ) (L : List Name) : ∃ r : ℂ, sg σ (word L) = r • word L := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons l L ih =>
    obtain ⟨r, hr⟩ := ih
    have : ∃ s : ℂ, sg σ l.letter = s • l.letter := by
      obtain ⟨t, c, i⟩ := l
      fin_cases t
      · exact ⟨σ, sg_od _ _⟩
      · exact ⟨σ, sg_od _ _⟩
      · exact ⟨1, (sg_ev _ _).trans (one_smul _ _).symm⟩
      · exact ⟨1, (sg_ev _ _).trans (one_smul _ _).symm⟩
    obtain ⟨s, hs⟩ := this
    exact ⟨s * r, by rw [word_cons, map_mul, hs, hr, smul_mul_smul_comm]⟩

/-- The free product keeps the polynomials in good letters. -/
theorem ope_wd (n u) {A V : Alg} (hA : A ∈ Wd Set.univ) (hV : V ∈ Wd Set.univ) : ope n u A V ∈ Wd Set.univ := by
  refine wd_le (P := (Wd Set.univ).comap ((ope n u).flip V)) (fun L hL w => ?_) hA
  clear w
  change ope n u (word L) V ∈ Wd Set.univ
  induction L generalizing V with
  | nil => rw [word_nil, ope_one]; exact hV
  | cons l L ih =>
    have hL' : ∀ l ∈ L, l.Good := fun l hl => hL l (by simp [hl])
    obtain ⟨K, σ, Y, hK, hY, -, e⟩ := step_letter u (hL l (by simp))
    obtain ⟨r, hr⟩ := sg_word σ L
    rw [word_cons, e, hr, map_smul, LinearMap.smul_apply]
    exact add_mem (mul_univ (hY n) (ih hV hL')) (Submodule.smul_mem _ _ (ih (hK V hV) hL'))

/-! ## The gauge group -/

/-- The action of `colour R` on the letters. -/
def rl (R : Matrix (Fin 3) (Fin 3) ℝ) : Lett →ₗ[ℂ] Lett := LinearMap.pi fun c => ∑ c', (R c c' : ℂ) • LinearMap.proj c'
theorem rl_ev (R l) : colour R (ev l) = ev (rl R l) := sub_ev _ _ _
theorem rl_od (R l) : colour R (od l) = od (rl R l) := sub_od _ _ _
theorem rl_apply (R l c) : rl R l c = ∑ c', (R c c' : ℂ) • l c' := by simp [rl]
theorem rl_single (R) (i : Fin 3) (x : Spin × Spin) : rl R (Pi.single i x) = ∑ c, (R c i : ℂ) • (Pi.single c x : Lett) := by
  funext c
  rw [rl_apply, Finset.sum_apply, Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single c (fun b _ hb => by rw [Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  simp
theorem rl_tl (R n u l) : tl n u (rl R l) = rl R (tl n u l) := by
  funext c
  rw [tl_apply, rl_apply, rl_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.mul_sum, mul_smul_comm, tl_apply]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.mul_sum, mul_smul_comm, tl_apply]

/-- The contractions are invariant. -/
theorem pair_rl (ε u) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (l l' : Lett) : pair ε u (rl R l) (rl R l') = pair ε u l l' := by
  have o (i j : Fin 3) : ∑ c, (R.1 c i : ℂ) * (R.1 c j : ℂ) = if i = j then 1 else 0 := by
    have := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 R.2).1) i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
    rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← this]; push_cast; rfl
  have s (i j : Fin 3) (x y : Spin × Spin) : pair ε u (rl R (Pi.single i x)) (rl R (Pi.single j y)) = pair ε u (Pi.single i x) (Pi.single j y) := by
    obtain ⟨X, e⟩ : ∃ X, ∀ c c' : Fin 3, pair ε u (Pi.single c x) (Pi.single c' y) = if c = c' then X else 0 :=
      ⟨_, fun c c' => pair_single _ _ _ _ _ _⟩
    rw [rl_single, rl_single]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, e, smul_eq_mul]
    calc _ = (∑ c, (R.1 c i : ℂ) * (R.1 c j : ℂ)) * X := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb, hb.symm]) (by simp), if_pos rfl]; ring
      _ = _ := by rw [o]; split_ifs <;> simp
  rw [← Finset.univ_sum_single l, ← Finset.univ_sum_single l']
  simp only [map_sum, LinearMap.sum_apply, s]

theorem cE_colour (u l V) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : cE u (rl R l) (colour R V) = colour R (cE u l V) := by
  have := (isDer_cE u l).comp_hom (isDer_cE u (rl R l)) (φ := colour R) (sub_sg 1 _ _) 1
    (fun l' => by rw [rl_ev, cE_ev, cE_ev, AlgHom.commutes, one_smul]; simp [pair_rl])
    (fun l' => by rw [rl_od, cE_od, cE_od, map_zero, smul_zero]) V
  rw [this, one_smul]
theorem cO_colour (u l V) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : cO u (rl R l) (colour R V) = colour R (cO u l V) := by
  have := (isDer_cO u l).comp_hom (isDer_cO u (rl R l)) (φ := colour R) (sub_sg (-1) _ _) 1
    (fun l' => by rw [rl_ev, cO_ev, cO_ev, map_zero, smul_zero])
    (fun l' => by rw [rl_od, cO_od, cO_od, AlgHom.commutes, one_smul, pair_rl]) V
  rw [this, one_smul]

/-- The gauge group acts on both factors. -/
theorem ope_colour (n u) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Alg) :
    ∀ V, colour R (ope n u A V) = ope n u (colour R A) (colour R V) := by
  refine ope_ind (C := fun A => ∀ V, colour R (ope n u A V) = ope n u (colour R A) (colour R V)) (fun r V => ?_) (fun r A hA V => ?_)
    (fun l A hA V => ?_)
    (fun l A hA hA' V => ?_) (fun x y hx hy V => ?_) A
  · rw [AlgHom.commutes, ope_c, ope_c, map_smul]
  · simp only [map_smul, LinearMap.smul_apply, hA]
  · rw [map_mul (colour R.1), rl_ev, ope_ev, ope_ev, map_add, map_mul (colour R.1), rl_ev, rl_tl, cE_colour, hA, hA]
  · rw [map_mul (colour R.1), rl_od, ope_od, ope_od, map_add, map_mul (colour R.1), rl_od, rl_tl, cO_colour, par_colour, hA, hA']
  · simp only [map_add, LinearMap.add_apply, hx, hy]

/-- **The node `OpeStable`.** -/
theorem opeStable : OpeStable := fun n u A hA V hV =>
  ⟨ope_wd n u hA.1 hV.1, inv_iff.2 fun R => by rw [ope_colour, inv_iff.1 hA.2, inv_iff.1 hV.2]⟩

example : OpeStable := opeStable

end Recon.Free

#print axioms Recon.Free.opeStable
