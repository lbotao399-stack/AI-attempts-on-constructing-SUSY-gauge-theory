import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


abbrev Iso := Space ≃ₗᵢ[ℝ] Space

def Signed (R : Iso) := ∀ j, ∃ k, ∀ x : Space, |R x j| = |x k|

theorem Signed.trans {R T : Iso} (h : Signed R) (g : Signed T) : Signed (R.trans T) := by
  intro j
  obtain ⟨k, hk⟩ := g j
  obtain ⟨l, hl⟩ := h k
  exact ⟨l, fun x => (hk (R x)).trans (hl x)⟩

theorem Signed.symm {R : Iso} (h : Signed R) : Signed R.symm := by
  choose k hk using h
  have inj : Function.Injective k := by
    intro a b hab
    have eq := (hk a (R.symm (EuclideanSpace.single a 1))).trans
      ((congrArg (fun j => |(R.symm (EuclideanSpace.single a 1)) j|) hab).trans (hk b _).symm)
    by_contra hne
    simp [Ne.symm hne] at eq
  intro j
  obtain ⟨a, rfl⟩ := Finite.surjective_of_injective inj j
  exact ⟨a, fun x => by simpa using (hk a (R.symm x)).symm⟩

theorem signedMirror (μ : Fin 4) : Signed (mirror μ) :=
  fun j => ⟨j, fun x => by rw [mirror_apply]; split <;> simp⟩

theorem quat_inj : Function.Injective quaternion := by
  intro x y h
  have a := congrArg (fun M => M 0 0) h
  have b := congrArg (fun M => M 0 1) h
  simp [quaternion, Fin.sum_univ_three, pauli] at a b
  have c := congrArg Complex.re a
  have d := congrArg Complex.im a
  have e := congrArg Complex.re b
  have f := congrArg Complex.im b
  simp at c d e f
  ext j
  fin_cases j <;> simp_all

theorem quat_mirror (x : Space) : quaternion (mirror 3 x) = - (quaternion x)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion, mirror_apply, Fin.sum_univ_three, pauli] <;> ring

def bar : SL2 →* SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)

theorem bar_val (A : SL2) : (bar A).val = A.val.map conj := rfl

theorem bar_bar (A : SL2) : bar (bar A) = A := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change conj (conj (A.val i j)) = _
  simp

/-- A signed permutation and its spin lift. -/
structure Lift (A B : SL2) (R : Iso) : Prop where
  left : A.val ∈ unitaryGroup (Fin 2) ℂ
  right : B.val ∈ unitaryGroup (Fin 2) ℂ
  signed : Signed R
  turn : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ

theorem Lift.angle {A B : SL2} {R : Iso} (h : Lift A B R) : RightAngle A B := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun v => (R (WithLp.toLp 2 v)).ofLp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨h.left, h.right, L.toMatrix', fun y => ?_, fun i j => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact h.turn y
  obtain ⟨k, hk⟩ := h.signed i
  rw [LinearMap.toMatrix'_apply]
  change R (EuclideanSpace.single j 1) i = 0 ∨ R (EuclideanSpace.single j 1) i = 1 ∨ R (EuclideanSpace.single j 1) i = -1
  have he := hk (EuclideanSpace.single j 1)
  simp only [PiLp.single_apply] at he
  split at he
  · right; exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using he)
  · left; simpa using he

theorem Lift.mul {A B C D : SL2} {R T : Iso} (h : Lift A B R) (g : Lift C D T) :
    Lift (A*C) (B*D) (T.trans R) where
  left := (unitaryGroup (Fin 2) ℂ).mul_mem h.left g.left
  right := (unitaryGroup (Fin 2) ℂ).mul_mem h.right g.right
  signed := g.signed.trans h.signed
  turn x := by
    change quaternion (R (T x)) = (A.val*C.val) * _ * (B.val*D.val)ᵀ
    rw [h.turn, g.turn, transpose_mul]; simp only [mul_assoc]

theorem Lift.other {A : SL2} {R : Iso} (h : Lift A 1 R) :
    Lift 1 (bar A) (((mirror 3).trans R).trans (mirror 3)) where
  left := h.right
  right := by
    rw [bar_val, Matrix.mem_unitaryGroup_iff]
    have := congrArg (Matrix.map · (conj : ℂ → ℂ)) (Matrix.mem_unitaryGroup_iff.mp h.left)
    ext i j
    have he := congrArg (fun M => M i j) this
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using he
  signed := ((signedMirror _).trans h.signed).trans (signedMirror _)
  turn x := by
    change quaternion (mirror 3 (R (mirror 3 x))) = (1 : Matrix _ _ ℂ) * _ * (A.val.map conj)ᵀ
    rw [quat_mirror, h.turn, quat_mirror]
    simp
    rfl

/-- Left multiplication by the four basis quaternions. -/
def P (μ : Fin 4) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 := (![![3,2,1,0], ![2,3,0,1], ![1,0,3,2], ![0,1,2,3]] : Fin 4 → Fin 4 → Fin 4) μ
  ⟨f, f, by revert μ; decide, by revert μ; decide⟩

def negC (μ j : Fin 4) : Bool :=
  (![![false,true,false,true], ![false,false,true,true], ![true,false,false,true],
    ![false,false,false,false]] : Fin 4 → Fin 4 → Bool) μ j

def T (μ : Fin 4) : Iso :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (P μ)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun j => if negC μ j then .neg ℝ else .refl ℝ ℝ)

theorem T_apply (μ j : Fin 4) (x : Space) :
    T μ x j = if negC μ j then -x ((P μ).symm j) else x ((P μ).symm j) := by
  unfold T
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> rfl

theorem T_time (μ : Fin 4) (x : Space) : T μ x μ = x 3 := by
  rw [T_apply]; fin_cases μ <;> rfl

theorem T_flip (μ : Fin 4) (x : Space) : T μ (mirror 3 x) = mirror μ (T μ x) := by
  ext j
  fin_cases μ <;> fin_cases j <;> simp [T_apply, mirror_apply, negC, P]

def q (μ : Fin 4) : SL2 :=
  ⟨(![!![0,-I;-I,0], !![0,-1;1,0], !![-I,0;0,I], 1] : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) μ,
   by fin_cases μ <;> simp [Matrix.det_fin_two]⟩

set_option maxHeartbeats 1200000 in
theorem basis (μ : Fin 4) : Lift (q μ) 1 (T μ) where
  left := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      simp [q, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  right := (unitaryGroup _ _).one_mem
  signed j := ⟨(P μ).symm j, fun x => by rw [T_apply]; split <;> simp⟩
  turn x := by
    simp only [Matrix.SpecialLinearGroup.coe_one, transpose_one, mul_one]
    ext i j
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;>
      simp [q, quaternion, Fin.sum_univ_three, pauli, T_apply, negC, P]

end WordN
end
end TargetReconstruction.Periodic
