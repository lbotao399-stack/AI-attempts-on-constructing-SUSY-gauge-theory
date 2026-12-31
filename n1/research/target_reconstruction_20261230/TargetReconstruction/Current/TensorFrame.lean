import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.Turn
import TargetReconstruction.Cone.Var
import TargetReconstruction.Rotation.SplitFrame

/-!
# Turns of the box and of the weights by right angles
-/

namespace TargetReconstruction.Current.Tensor
open Matrix Complex Paper Cone Cone.Turn Rotation.Split
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open Rotation.Integration

private lemma quatDet (x : Space) : (quaternion x).det = ↑(∑ i, x i ^ 2) := by
  rw [quat,det_fin_two]
  simp [Fin.sum_univ_four]
  ring_nf
  simp
  ring

private lemma col (R : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    R *ᵥ (axis j).ofLp = fun i => R i j := by
  funext i
  simp [mulVec,dotProduct,axis,PiLp.single_apply]

/-- Each column has squared length one because the spin matrices preserve determinants. -/
lemma unitColumn {A B : SL2} {R} (h : Turns A B R) (j : Fin 4) :
    ∑ i, R i j ^ 2 = 1 := by
  have e := congrArg Matrix.det (h (axis j))
  rw [col,det_mul,det_mul,det_transpose,A.property,B.property,quatDet,quatDet] at e
  apply Complex.ofReal_injective
  simpa [axis,PiLp.single_apply] using e

/-- The signed entries and the quaternion action determine a signed coordinate frame. -/
lemma asFrame {A B : SL2} {R} (a : RightAngle A B) (h : Turns A B R) :
    ∃ F : Rotation.Split.Frame, F.g = (A,B) ∧ F.mat = R := by
  obtain ⟨ha,hb,S,t,hs⟩ := a
  have eq : R = S := by
    ext i j
    have e := quatInj ((h (axis j)).trans (t (axis j)).symm)
    rw [col,col] at e
    exact congrArg (fun p : Space => p i) e
  subst S
  have inj : Function.Injective R.mulVecLin := by
    intro x y e
    have et : quaternion (WithLp.toLp 2 (R *ᵥ x)) = quaternion (WithLp.toLp 2 (R *ᵥ y)) :=
      congrArg (fun z => quaternion (WithLp.toLp 2 z)) e
    have q := congrArg (fun M => (A⁻¹).val * M * (B⁻¹).valᵀ)
      (((h (WithLp.toLp 2 x)).symm.trans et).trans (h (WithLp.toLp 2 y)))
    have l : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have r : B.valᵀ * (B⁻¹).valᵀ = 1 := by
      rw [← transpose_mul,← val_mul,inv_mul_cancel,val_one,transpose_one]
    simp only [← Matrix.mul_assoc,l,Matrix.one_mul] at q
    simp only [Matrix.mul_assoc,r,Matrix.mul_one] at q
    exact congrArg WithLp.ofLp (quatInj q)
  have rows (i : Fin 4) : ∃ j, R i j ≠ 0 := by
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj (fun _ => 1)
    by_contra! he
    have e : (R *ᵥ x) i = 1 := congrFun hx i
    simp [mulVec,dotProduct,he] at e
  choose p hp using rows
  have sign (i : Fin 4) := (hs i (p i)).resolve_left (hp i)
  have unique (i k : Fin 4) (ne : k ≠ i) : R k (p i) = 0 := by
    have b := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({k,i} : Finset (Fin 4))) (f := fun l => R l (p i) ^ 2)
      (fun _ _ _ => sq_nonneg _)
    rw [unitColumn h, Finset.sum_pair ne] at b
    rcases sign i with e|e <;> nlinarith
  have hi : Function.Injective p := by
    intro i k he
    by_contra ne
    exact hp i (he.symm ▸ unique k i ne)
  let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  have entries (i j : Fin 4) : (if π i = j then R i (p i) else 0) = R i j := by
    obtain ⟨k,rfl⟩ := π.surjective j
    by_cases e : i = k
    · subst k; simp [π]
    rw [if_neg (π.injective.ne e)]
    exact (unique k i e).symm
  refine ⟨⟨(A,B),π,fun i => R i (p i),sign,ha,hb,fun x => ?_⟩,rfl,Matrix.ext entries⟩
  rw [← h]
  congr 1
  ext i
  change R i (p i) * x (π i) = (R *ᵥ x.ofLp) i
  symm
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single (π i)]
  · rfl
  · intro j _ hj
    change R i j * x j = 0
    rw [← entries i j,if_neg hj.symm,zero_mul]
  · simp

abbrev Basis := Rotation.Split.Frame
variable (F : Basis)

def timeSign (i : Fin 4) : ℝ := if i = 3 then -1 else 1

/-- Reflecting on both sides exchanges the two spin factors and conjugates them. -/
def reflected : Basis where
  g := adj F.g
  π := F.π
  s i := timeSign i * F.s i * timeSign (F.π i)
  signs i := by
    rcases F.signs i with e|e <;> dsimp only [timeSign] <;> split_ifs <;> simp [e]
  act := by
    convert F.act.adj using 1
    ext x i
    simp [Words.flip_coord,timeSign]
    split_ifs <;> ring

lemma onto : Function.Surjective F.f := by
  intro x
  refine ⟨WithLp.toLp 2 (fun i => F.s (F.π.symm i) * x (F.π.symm i)), ?_⟩
  ext i
  rcases F.signs i with e|e <;> simp [Rotation.Split.Frame.apply,e]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
    {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y : ℂ}

/-- The weighted current transforms by the normal sign and a row of the inverse spin matrix. -/
lemma normal (h : TargetLabels o o' j) (z y : ℂ) (α : Fin 2) (i : Fin 4) :
    wt i • (∑ β, (F.g.1⁻¹).val α β • J j z y β i) =
      ((F.s i : ℂ) * wt (F.π i)) • o.rot F.g (J j z y α (F.π i)) := by
  rw [← current_map h F.g.1 F.g.2,Finset.smul_sum]
  simp only [smul_smul,← wt_rot _ _ F.f F.act.2.2]
  rw [Finset.sum_eq_single (F.π i)]
  · simp [Rotation.Split.Frame.apply,axis]
  · intro ν _ hn
    simp [Rotation.Split.Frame.apply,axis,Ne.symm hn]
  · simp

/-- The adjugate of an axis quaternion has the reciprocal Wick weight. -/
lemma dualAxis (i : Fin 4) (r : ℝ) :
    adjugate (quaternion (r • axis i)) = ((r : ℂ) / wt i) • sigma i := by
  have hr : quaternion (r • axis i) = (r : ℂ) • quaternion (axis i) := by
    rw [quat,quat]
    ext a b
    generalize axis i = v; fin_cases a <;> fin_cases b <;> simp <;> ring
  have lin (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      adjugate (a • M) = a • adjugate M := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [adjugate_fin_two]
  rw [hr,axis_quat,lin,lin,adj_sigma,smul_smul,smul_smul]
  congr 1
  unfold wt metric
  split_ifs <;> simp [div_eq_mul_inv]

/-- Contracting both inverse spin matrices against a weighted Pauli matrix rotates its axis. -/
lemma dual (i : Fin 4) :
    (F.g.2⁻¹).valᵀ * ((1 / wt (F.π i)) • sigma (F.π i)) * (F.g.1⁻¹).val =
      ((F.s i : ℂ) / wt i) • sigma i := by
  have e : F.f (axis (F.π i)) = F.s i • axis i := by
    ext l
    by_cases h : l = i
    · subst l; simp [Rotation.Split.Frame.apply,axis]
    simp [Rotation.Split.Frame.apply,axis,h]
  rw [← dualAxis,← e]
  have he : quaternion (F.f (axis (F.π i))) =
      F.g.1.val * quaternion (axis (F.π i)) * F.g.2.valᵀ := F.act.2.2 _
  have u := dualAxis (F.π i) 1
  rw [one_smul,ofReal_one] at u
  rw [he,adjugate_mul_distrib,adjugate_mul_distrib,← adjugate_transpose,u,← Matrix.mul_assoc]
  rfl

end
end TargetReconstruction.Current.Tensor
