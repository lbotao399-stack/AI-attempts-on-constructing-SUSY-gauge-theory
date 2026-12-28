import LocalBounds.Joint

/-!
# Two-sided transfer with independent left and right cutoffs

Use each mesh twice, at the origin and against the test. The same
coefficients then occur in the convergence of the bare block and of
its smeared version. There is no spectral assumption about the norm
or the number of summands in the resulting lists.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace FourierTransform
namespace XuGap
open Compose

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "Op" H:max => H →L[ℂ] H
local notation "Test" => SchwartzMap Momentum ℂ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {b d : ℝ}

private def phase₄ (x p : Momentum) := Complex.exp ((↑⟪x,p⟫_ℝ : ℂ) * Complex.I)

private theorem wave_int (p : Momentum) (f : Test) (A : Op H) :
    Integrable (fun x => f x • (phase₄ x p • A)) := by
  have h : Continuous (fun x => phase₄ x p) :=
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const).cexp
  refine smear_integrable volume f (h.smul continuous_const) (M := ‖A‖) ?_
  intro x
  exact (norm_smul (phase₄ x p) A).le.trans (by simp [phase₄,Complex.norm_exp])

private theorem swap_phase (x p q : Momentum) (r : ℝ) :
    D2.phase (coordinates (r • x)) p * D2.phase (-coordinates (r • x)) q =
      phase₄ x (r • (p-q)) := by
  rw [D2.phase,D2.phase,phase₄,← Complex.exp_add,map_neg,
    ContinuousLinearEquiv.symm_apply_apply,inner_neg_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,inner_sub_right]
  congr 1
  push_cast
  ring

private theorem mesh_entry (u : D2.Mesh H b) (v : D2.Mesh H d) (A : Op H)
    (r : ℝ) (x : Momentum) :
    u.atX (coordinates (r • x)) * A * v.atX (-coordinates (r • x)) =
      ∑ i, ∑ j, phase₄ x (r • (u.p i - v.p j)) • (u.B i * A * v.B j) := by
  rw [D2.Mesh.atX,D2.Mesh.atX,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,swap_phase]

private theorem weight (p : Momentum) (f : Test) (A : Op H) :
    (∫ x, f x • (phase₄ x p • A)) = 𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • p) • A := by
  simp_rw [smul_smul]
  rw [integral_smul_const]
  exact congrArg (fun c : ℂ => c • A) (D4.frequency_formula f p)

private theorem mesh_read (u : D2.Mesh H b) (v : D2.Mesh H d) (A : Op H)
    (r : ℝ) (f : Test) :
    (∫ x, f x • (u.atX (coordinates (r • x)) * A * v.atX (-coordinates (r • x)))) =
      ∑ i, ∑ j, 𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • (r • (u.p i-v.p j))) •
        (u.B i * A * v.B j) := by
  simp_rw [mesh_entry,Finset.smul_sum]
  rw [integral_finset_sum _ (fun _ _ => integrable_finset_sum _ (fun _ _ => wave_int _ _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun _ _ => wave_int _ _ _)]
  apply Finset.sum_congr rfl
  intro j _
  exact weight _ _ _

private def enumerate {ι : Type} [Fintype ι] {Y : Type*} [Zero Y] (f : ι → Y) (n : ℕ) : Y :=
  if h : n < Fintype.card ι then f ((Fintype.equivFin ι).symm ⟨n,h⟩) else 0

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem enumerate_sum {m n : ℕ} (p : Fin m × Fin n → Momentum)
    (q : Fin m × Fin n → Momentum) (A : Fin m × Fin n → H)
    (C : Momentum → Momentum → H → H) :
    (∑ j ∈ Finset.range (Fintype.card (Fin m × Fin n)),
      C (enumerate p j) (enumerate q j) (enumerate A j)) =
    ∑ i, ∑ j, C (p (i,j)) (q (i,j)) (A (i,j)) := by
  let e := (Fintype.equivFin (Fin m × Fin n)).symm
  have h := e.sum_comp fun z => C (p z) (q z) (A z)
  rw [Fintype.sum_prod_type] at h
  rw [Finset.sum_range,← h]
  exact Finset.sum_congr rfl fun i _ => by simp only [enumerate,dif_pos i.isLt,e]

omit [CompleteSpace H] in
private theorem apply_at (w : H) {L : ℕ → Op H} {A : Op H} (h : Tendsto L atTop (𝓝 A)) :
    Tendsto (fun n => L n w) atTop (𝓝 (A w)) :=
  ((ContinuousLinearMap.apply ℂ H w).continuous.tendsto A).comp h

def Compose.convolution (L R : Spacetime → Op H) (A : Op H)
    (r : ℝ) (f : Test) :=
  ∫ x, f x • (L (coordinates (r • x)) * A * R (-coordinates (r • x)))

/-- Both inputs have positive frequency. The sign is inserted on the
right only, before applying the Fourier transform. -/
theorem Compose.transfer_lists {K J : Set Momentum} {L R : Spacetime → Op H}
    (u : ℕ → D2.Mesh H b) (v : ℕ → D2.Mesh H d)
    (hu : ∀ n i, (u n).p i ∈ K) (hv : ∀ n i, (v n).p i ∈ J)
    (bu : ∀ n x, ‖(u n).atX x‖ ≤ 1) (bv : ∀ n x, ‖(v n).atX x‖ ≤ 1)
    (lu : ∀ x, Tendsto (fun n => (u n).atX x) atTop (𝓝 (L x)))
    (lv : ∀ x, Tendsto (fun n => (v n).atX x) atTop (𝓝 (R x)))
    (A : Op H) (r : ℝ) (f : Test) (w : H) :
    ∃ (N : ℕ → ℕ) (a : ℕ → ℕ → H) (p q : ℕ → ℕ → Momentum),
      (∀ n i, i < N n → p n i ∈ K ∧ q n i ∈ J) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i) atTop (𝓝 ((L 0 * A * R 0) w)) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range (N n),
        𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • (r • (p n i-q n i))) • a n i)
        atTop (𝓝 (convolution L R A r f w)) := by
  let I (n : ℕ) := Fin (u n).count × Fin (v n).count
  let p (n : ℕ) := fun i : I n => (u n).p i.1
  let q (n : ℕ) := fun i : I n => (v n).p i.2
  let a (n : ℕ) := fun i : I n => ((u n).B i.1 * A * (v n).B i.2) w
  refine ⟨fun n => Fintype.card (I n),fun n => enumerate (a n),
    fun n => enumerate (p n),fun n => enumerate (q n),?_,?_,?_⟩
  · intro n i hi
    simp only [enumerate,dif_pos hi]
    exact ⟨hu n _,hv n _⟩
  · have t := apply_at w (((lu 0).mul_const A).mul (lv 0))
    apply t.congr'
    filter_upwards with n
    have h := enumerate_sum (p n) (q n) (a n) (fun _ _ z => z)
    have eq : (u n).atX 0 * A * (v n).atX 0 =
        ∑ i, ∑ j, (u n).B i * A * (v n).B j := by
      simpa only [smul_zero,map_zero,neg_zero,phase₄,inner_zero_left,Complex.ofReal_zero,
        zero_mul,Complex.exp_zero,one_smul] using mesh_entry (u n) (v n) A r 0
    rw [eq]
    simp only [ContinuousLinearMap.sum_apply]
    exact h.symm
  · let Z (n : ℕ) (x : Momentum) :=
      (u n).atX (coordinates (r • x)) * A * (v n).atX (-coordinates (r • x))
    have cont (n : ℕ) : Continuous (Z n) := by
      have c {E : ℝ} (a : D2.Mesh H E) : Continuous a.atX :=
        continuous_finset_sum _ (fun i _ => by
          have h := D2.phase_cont 1 (a.p i)
          simp only [one_smul] at h
          exact h.smul continuous_const)
      have cx : Continuous (fun x : Momentum => coordinates (r • x)) :=
        coordinates.continuous.comp (continuous_const.smul continuous_id)
      exact (((c (u n)).comp cx).mul continuous_const).mul ((c (v n)).comp cx.neg)
    have lim : Tendsto (fun n => ∫ x, f x • Z n x) atTop (𝓝 (convolution L R A r f)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ‖A‖)
        (fun n => (f.continuous.smul (cont n)).aestronglyMeasurable)
        (f.integrable.norm.mul_const ‖A‖) ?_ ?_
      · intro n
        filter_upwards with x
        exact (norm_smul (f x) (Z n x)).le.trans
          (mul_le_mul_of_nonneg_left (block_norm _ _ _ (bu n _) (bv n _)) (norm_nonneg _))
      · filter_upwards with x
        exact (((lu _).mul_const A).mul (lv _)).const_smul _
    apply (apply_at w lim).congr'
    filter_upwards with n
    unfold Z
    rw [mesh_read]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    exact (enumerate_sum (p n) (q n) (a n)
      (fun s t z => 𝓕 (⇑f) ((-(2*Real.pi)⁻¹) • (r • (s-t))) • z)).symm

#print axioms XuGap.Compose.transfer_lists
end XuGap
