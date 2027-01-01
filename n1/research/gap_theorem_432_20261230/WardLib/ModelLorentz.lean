import GoT.Lib.Lorentz
import WardLib.ModelCharges
import XuGap.WeightedRay

/-! Lorentz maps: momentum map of `Model`, measure, and the action on upstream's labels. -/

open GoT GoT.Ward GoT.Lorentz Matrix Complex MeasureTheory

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GoT.WardLib.ModelLorentz

open GoT.WardLib.ModelCharges

variable {T : Theory}

/-- `conj A` and `Aᴴ`. -/
def cA : SL2 →* SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

theorem cA_val (A : SL2) : (cA A).1 = A.1.map conj := rfl

def hc (A : SL2) : SL2 := ⟨A.1ᴴ, by rw [Matrix.det_conjTranspose, A.2, star_one]⟩

/-- Euclidean pairing, as in upstream's waves. -/
def pr (x k : E4) : ℝ := ∑ i, x i * k i

theorem pr_trace (x k : E4) : ((2 * pr x k : ℝ) : ℂ) = (mink x * mink k).trace := by
  obtain ⟨a, b, c, d⟩ := mink_entries x
  obtain ⟨a', b', c', d'⟩ := mink_entries k
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, a', b', c', d', pr,
    Fin.sum_univ_four]
  apply Complex.ext <;> simp <;> ring

theorem pr_lorentz (A : SL2) (x k : E4) : pr (lorentz A x) k = pr x (lorentz (hc A) k) := by
  have : ((2 * pr (lorentz A x) k : ℝ) : ℂ) = ((2 * pr x (lorentz (hc A) k) : ℝ) : ℂ) := by
    rw [pr_trace, pr_trace, mink_lorentz, mink_lorentz]
    change _ = (mink x * (A.1ᴴ * mink k * A.1ᴴᴴ)).trace
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have := ofReal_injective this
  linarith

theorem pr_ext {k l : E4} (h : ∀ x, pr x k = pr x l) : k = l := by
  ext i
  simpa [pr, PiLp.single_apply] using h (EuclideanSpace.single i 1)

theorem pr_smul (t : ℝ) (x k : E4) : pr (t • x) k = t * pr x k := by
  simp [pr, Finset.mul_sum, mul_assoc]

theorem wave_pr (x k : E4) : XuGap.translationWave (XuGap.splitPosition x) (XuGap.splitPosition k) =
    cexp (I * (pr x k : ℂ)) := by
  simp only [XuGap.translationWave, XuGap.timePhase, XuGap.splitPosition, PiLp.inner_apply, pr]
  congr 1
  simp [Fin.sum_univ_three, Fin.sum_univ_four]
  try rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
  ring

/-- Real phases that agree on all multiples are equal. -/
theorem phase_eq {a b : ℝ} (h : ∀ t : ℝ, cexp (I * ((t * a : ℝ) : ℂ)) = cexp (I * ((t * b : ℝ) : ℂ))) : a = b := by
  have d (a : ℝ) : HasDerivAt (fun t : ℝ => cexp (I * ((t * a : ℝ) : ℂ))) (I * a) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const a).ofReal_comp.const_mul I).cexp
    simpa using this
  have := (d a).unique (by simpa only [h] using d b)
  exact_mod_cast mul_left_cancel₀ I_ne_zero this

/-- The momentum map of the action is fixed by its position map. -/
theorem momenta (M : Model T) (g : SL2) (k : E4) : lorentz (hc g) (M.Z.action.onMomenta g k) = k := by
  refine pr_ext fun x => ?_
  rw [← pr_lorentz]
  refine phase_eq fun t => ?_
  have e := M.Z.action.dual g (t • x) (XuGap.splitPosition k)
  have s : M.Z.action.momentum g (XuGap.splitPosition k) = XuGap.splitPosition (M.Z.action.onMomenta g k) :=
    (XuGap.split_joint _).symm
  rw [s, M.position, wave_pr, wave_pr, map_smul, pr_smul, pr_smul] at e
  exact e

theorem momenta_eq (M : Model T) (g : SL2) (k : E4) : M.Z.action.onMomenta g k = lorentz (hc g)⁻¹ k := by
  conv_rhs => rw [← momenta M g k]
  rw [lorentz_inv]

theorem entry_cont (i j : Fin 2) : Continuous fun g : SL2 => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem lorentz_cont : Continuous fun x : SL2 × E4 => lorentz (hc x.1)⁻¹ x.2 := by
  have e : Continuous fun x : SL2 × E4 => (hc x.1)⁻¹.1 := by
    have : (fun x : SL2 × E4 => (hc x.1)⁻¹.1) = fun x => (x.1.1ᴴ).adjugate := by
      funext x; rw [Matrix.SpecialLinearGroup.coe_inv]; rfl
    rw [this]
    exact (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose.matrix_adjugate
  have m : Continuous fun x : SL2 × E4 => mink x.2 := by
    unfold mink
    refine continuous_finsetSum _ fun μ _ => Continuous.fun_smul ?_ continuous_const
    exact continuous_ofReal.comp ((EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp continuous_snd)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp (continuous_pi fun μ => ?_)
  exact continuous_re.comp (((continuous_const.matrix_mul ((e.matrix_mul m).matrix_mul
    e.matrix_conjTranspose)).matrix_trace).div_const 2)

/-! ### Lorentz maps preserve the measure -/

theorem det_abs (A : SL2) : |LinearMap.det (lorentz A)| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := LinearMap.toMatrix b b (lorentz A)
  let η : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]
  have hη (x y : Fin 4 → ℝ) : x ⬝ᵥ (η *ᵥ y) = mdot ((WithLp.equiv 2 _).symm x) ((WithLp.equiv 2 _).symm y) := by
    simp [η, Matrix.mulVec_diagonal, dotProduct, mdot, Fin.sum_univ_four, Fin.sum_univ_three]
    try rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hL (x : Fin 4 → ℝ) : (WithLp.equiv 2 _).symm (L *ᵥ x) = lorentz A ((WithLp.equiv 2 _).symm x) := by
    have := LinearMap.toMatrix_mulVec_repr b b (lorentz A) ((WithLp.equiv 2 _).symm x)
    have r (y : E4) : (b.repr y : Fin 4 → ℝ) = (WithLp.equiv 2 _) y := by ext i; simp [b]
    rw [r, r] at this
    change (WithLp.equiv 2 _).symm (L *ᵥ ((WithLp.equiv 2 _) ((WithLp.equiv 2 _).symm x))) = _
    rw [this]; rfl
  have key : Lᵀ * η * L = η := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    refine dotProduct_eq _ _ fun x => ?_
    rw [dotProduct_comm, dotProduct_comm _ x, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hη, hη, hL, hL, mdot_lorentz]
  have d := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at d
  have e : η.det ≠ 0 := by simp [η, Matrix.det_diagonal, Fin.prod_univ_four]
  have q : L.det * L.det = 1 := by
    refine mul_right_cancel₀ e ?_
    linear_combination d
  rw [← LinearMap.det_toMatrix b]
  have : |L.det| * |L.det| = 1 := by rw [← abs_mul, q, abs_one]
  nlinarith [abs_nonneg L.det]

theorem lorentz_measure (A : SL2) : MeasurePreserving (lorentz A) (volume : Measure E4) volume := by
  have d := det_abs A
  have d0 : LinearMap.det (lorentz A) ≠ 0 := fun h => by simp [h] at d
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d0, abs_inv, d]
  simp

theorem integral_lorentz (A : SL2) (F : E4 → ℂ) : ∫ x, F (lorentz A x) = ∫ x, F x :=
  (lorentz_measure A).integral_comp (lorE A).toHomeomorph.measurableEmbedding F

theorem pb_apply (A : SL2) (f : Test) (x : E4) : pb A f (lorentz A x) = f x := by
  change f (lorentz A⁻¹ (lorentz A x)) = f x
  rw [lorentz_inv]

theorem integral_pb (A : SL2) (f : Test) : ∫ x, pb A f x = ∫ x, f x := by
  rw [← integral_lorentz A]; simp only [pb_apply]

/-! ### The action on labels -/

theorem ext_lor (h : Core T) (A : SL2) (V : T.L) (z : ℂ) (f : Test) :
    lo T A * ext T (V, z) f = ext T (T.rot (A, cA A) V, z) (pb A f) * lo T A := by
  ext v
  have a := congrArg (fun X : Module.End ℂ T.U.smooth => X v) (lor_field h A (cA A) rfl V f)
  simp only [Module.End.mul_apply, ext_apply, map_add, map_smul, integral_pb] at a ⊢
  rw [a]

theorem ker_act (h : Core T) (A : SL2) :
    LinearMap.ker (ext T) ≤ (LinearMap.ker (ext T)).comap ((T.rot (A, cA A)).prodMap LinearMap.id) := by
  rintro ⟨V, z⟩ hV
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  refine LinearMap.ext fun f => ?_
  have e := ext_lor h A V z (pb A⁻¹ f)
  rw [pb_surj, LinearMap.mem_ker.mp hV] at e
  refine lo_cancel A (e.symm.trans ?_)
  simp

def act (h : Core T) (A : SL2) : Module.End ℂ (Lab T) := Submodule.mapQ _ _ _ (ker_act h A)

theorem act_lab (h : Core T) (A : SL2) (V : T.L) (z : ℂ) : act h A (lab T V z) = lab T (T.rot (A, cA A) V) z := rfl

theorem lab_ind {p : Lab T → Prop} (h : ∀ V z, p (lab T V z)) (l) : p l := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l; exact h V z

def actHom (h : Core T) : SL2 →* Module.End ℂ (Lab T) where
  toFun := act h
  map_one' := LinearMap.ext <| lab_ind fun V z => by
    rw [act_lab, map_one]; change lab T (T.rot 1 V) z = _; rw [map_one]; rfl
  map_mul' A B := LinearMap.ext <| lab_ind fun V z => by
    rw [Module.End.mul_apply, act_lab, act_lab, act_lab, map_mul]
    change lab T (T.rot ((A, cA A) * (B, cA B)) V) z = _; rw [map_mul]; rfl

end GoT.WardLib.ModelLorentz
