import GoT.Core

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

namespace WardProof.Pole

def pole : E4 := EuclideanSpace.single 0 1

theorem pole_norm : ‖pole‖ = 1 := by simp [pole]

theorem euc_pole : euc pole = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euc, pole, tm, pauli, Fin.sum_univ_four]

theorem euc_smul (c : ℝ) (x : E4) : euc (c • x) = (c : ℂ) • euc x := by
  simp only [euc, PiLp.smul_apply, smul_eq_mul, ofReal_mul, Finset.smul_sum, smul_smul]

theorem euc_neg (x : E4) : euc (-x) = -euc x := by simp [euc]

theorem sq_sum {w : E4} (h : ‖w‖ = 1) : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := by
  have k := EuclideanSpace.norm_eq w
  rw [h, eq_comm, Real.sqrt_eq_one] at k
  simpa [Fin.sum_univ_four] using k

theorem euc_val (w : E4) : euc w = !![(w 0 : ℂ) - I * w 3, -(I * w 1) - w 2; -(I * w 1) + w 2, w 0 + I * w 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euc, tm, pauli, Fin.sum_univ_four] <;> ring

theorem euc_det {w : E4} (h : ‖w‖ = 1) : (euc w).det = 1 := by
  have s : (w 0 : ℂ) ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (sq_sum h); push_cast at this; exact this
  rw [euc_val, det_fin_two_of]; linear_combination s - ((w 1 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2) * I_sq

def A (w : E4) (h : ‖w‖ = 1) : SL2 := ⟨euc w, euc_det h⟩

theorem A_unitary (w : E4) (h : ‖w‖ = 1) : (A w h).1 ∈ unitary M2 := by
  have s : (w 0 : ℂ) ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (sq_sum h); push_cast at this; exact this
  change euc w ∈ unitary M2
  have k : star (euc w) * euc w = 1 := by
    rw [euc_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> ring_nf <;> simp only [I_sq] <;>
      linear_combination s
  exact Unitary.mem_iff.mpr ⟨k, mul_eq_one_comm.mp k⟩

variable {T : Theory}

/-- the coordinates of a rotated label are polynomials in the direction -/
theorem poly_rot (h : Core T) (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ) (inv : Bool) :
    ∃ p : MvPolynomial (Fin 4) ℂ, ∀ (w : E4) (hw : ‖w‖ = 1),
      ℓ (T.rot ((if inv then (A w hw)⁻¹ else A w hw), 1) V) = p.eval fun μ => (w μ : ℂ) := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  let E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) :=
    !![.X 0 - .C I * .X 3, -(.C I * .X 1) - .X 2; -(.C I * .X 1) + .X 2, .X 0 + .C I * .X 3]
  let F : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) := if inv then E.adjugate else E
  refine ⟨MvPolynomial.bind₁ (fun i : Bool × Fin 2 × Fin 2 =>
    if i.1 then F i.2.1 i.2.2 else MvPolynomial.C ((1 : M2) i.2.1 i.2.2)) p, fun w hw => ?_⟩
  rw [hp, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
    MvPolynomial.aeval_bind₁]
  congr 2
  funext ⟨b, i, j⟩
  cases b
  · simp
  · cases inv <;> fin_cases i <;> fin_cases j <;>
      simp [F, E, A, euc_val, Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.coe_inv]

theorem shape (S0 : ℝ) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S0) :
    ((s / 2) • pole, -((s / 2) • pole)) ∈ Theory.Shape (1 / 2) S0 ∧
      dist ((s / 2) • pole) (-((s / 2) • pole)) = s := by
  have nm : ‖(s / 2) • pole‖ = s / 2 := by
    rw [norm_smul, pole_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have di : dist ((s / 2) • pole) (-((s / 2) • pole)) = s := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
  refine ⟨⟨fun e => ?_, ?_, ?_, ?_⟩, di⟩
  · have e' : (s / 2) • pole = -((s / 2) • pole) := e
    rw [← e', dist_self] at di; exact s0.ne di
  · change dist ((s / 2) • pole) (-((s / 2) • pole)) ≤ S0; rw [di]; exact s1
  · change ‖(s / 2) • pole‖ ≤ _ * dist ((s / 2) • pole) (-((s / 2) • pole)); rw [di, nm]; linarith
  · change ‖-((s / 2) • pole)‖ ≤ _ * dist ((s / 2) • pole) (-((s / 2) • pole)); rw [di, norm_neg, nm]; linarith

/-- coordinates on a finite-dimensional space of labels, as functionals on all labels -/
theorem coords (h : Core T) (n : ℕ) : ∃ (d : ℕ) (e : Fin d → T.L) (f : Fin d → T.L →ₗ[ℂ] ℂ),
    (∀ i, e i ∈ T.dim n) ∧ ∀ V ∈ T.dim n, V = ∑ i, f i V • e i := by
  have := h.dim_finite n
  let b := Module.finBasis ℂ (T.dim n)
  choose f hf using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => (b i : T.L), f, fun i => (b i).2, fun V hV => ?_⟩
  have k (i) : f i V = b.repr ⟨V, hV⟩ i := by
    have := LinearMap.congr_fun (hf i) ⟨V, hV⟩; simpa using this
  have := congrArg (Submodule.subtype _) (b.sum_repr ⟨V, hV⟩)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at this
  simp only [k]; exact this.symm

end WardProof.Pole

end GoT
