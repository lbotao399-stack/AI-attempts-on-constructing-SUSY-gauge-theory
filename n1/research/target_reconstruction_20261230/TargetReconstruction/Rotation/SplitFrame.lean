import TargetReconstruction.Rotation.SplitDots
import TargetReconstruction.Rotation.IntegrateGenerate

/-! Signed coordinate frames and their lifts. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


open Integration

abbrev Spin := SL2 × SL2
abbrev Ix := Fin 4
def Acts (g : Spin) (f : Space → Space) :=
  g.1.val ∈ unitaryGroup (Fin 2) ℂ ∧ g.2.val ∈ unitaryGroup (Fin 2) ℂ ∧
  ∀ x, quaternion (f x) = g.1.val * quaternion x * g.2.valᵀ

lemma Acts.mul {g h : Spin} {f u : Space → Space} (a : Acts g f) (b : Acts h u) :
    Acts (g*h) (f ∘ u) :=
  ⟨(unitaryGroup _ _).mul_mem a.1 b.1, (unitaryGroup _ _).mul_mem a.2.1 b.2.1,
    compose (R := f) (U := u) a.2.2 b.2.2⟩

private lemma invUnit {A : SL2} (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    (A⁻¹).val ∈ unitaryGroup (Fin 2) ℂ := by
  have e : (A⁻¹).val = star A.val := by
    have a : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
    rw [← one_mul (star _), ← a, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp h, Matrix.mul_one]
  rw [e, Matrix.mem_unitaryGroup_iff, star_star]
  exact Matrix.mem_unitaryGroup_iff'.mp h

lemma Acts.div {g h : Spin} {f u v : Space → Space} (a : Acts g f) (b : Acts h u)
    (e : ∀ x, f (v x) = u x) : Acts (g⁻¹*h) v := by
  refine ⟨(unitaryGroup _ _).mul_mem (invUnit a.1) b.1,
    (unitaryGroup _ _).mul_mem (invUnit a.2.1) b.2.1, fun x => ?_⟩
  have l : (g.1⁻¹).val * g.1.val = 1 := congrArg Subtype.val (inv_mul_cancel g.1)
  have r : (g.2⁻¹).val * g.2.val = 1 := congrArg Subtype.val (inv_mul_cancel g.2)
  change _ = ((g.1⁻¹).val * h.1.val) * _ * ((g.2⁻¹).val * h.2.val)ᵀ
  rw [transpose_mul]
  have t : g.1.val * quaternion (v x) * g.2.valᵀ = h.1.val * quaternion x * h.2.valᵀ := by rw [← a.2.2,e,b.2.2]
  calc
    _ = (g.1⁻¹).val * (g.1.val * quaternion (v x) * g.2.valᵀ) * (g.2⁻¹).valᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul,r,transpose_one,Matrix.mul_one]
    _ = _ := by rw [t]; simp only [Matrix.mul_assoc]

def bar (A : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A

private lemma barUnit {A : SL2} (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    (bar A).val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => conj (m i j))
    (Matrix.mem_unitaryGroup_iff.mp h)
  change ((A.val.map conj) * star (A.val.map conj)) i j = _
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite] using e

def adj (g : Spin) := (bar g.2, bar g.1)

private lemma quatFlip (x : Space) : quaternion (flip x) = -star (quaternion x) := by
  rw [quat,quat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, flip] <;> ring

lemma Acts.adj {g : Spin} {f : Space → Space} (a : Acts g f) :
    Acts (Split.adj g) (fun x => flip (f (flip x))) := by
  refine ⟨barUnit a.2.1, barUnit a.1, fun x => ?_⟩
  rw [quatFlip, a.2.2, quatFlip, star_mul, star_mul, star_neg, star_star]
  change _ = (g.2.val.map conj) * quaternion x * (g.1.val.map conj)ᵀ
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rfl

structure Frame where
  g : Spin
  π : Equiv.Perm Ix
  s : Ix → ℝ
  signs : Signs s
  act : Acts g (fun x => WithLp.toLp 2 fun i => s i * x (π i))

def Frame.f (d : Frame) (x : Space) : Space := WithLp.toLp 2 fun i => d.s i * x (d.π i)

lemma Frame.apply (d : Frame) (x : Space) (i : Ix) : d.f x i = d.s i * x (d.π i) := rfl

def Frame.mat (d : Frame) : Matrix Ix Ix ℝ := fun i j => if d.π i = j then d.s i else 0

lemma Frame.turns (d : Frame) : Turns d.g.1 d.g.2 d.mat := by
  intro x
  rw [← d.act.2.2]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, mat]

lemma Frame.right (d : Frame) : RightAngle d.g.1 d.g.2 := by
  refine ⟨d.act.1, d.act.2.1, d.mat, d.turns, fun i j => ?_⟩
  unfold mat
  split
  · exact Or.inr (d.signs i)
  · exact Or.inl rfl

lemma Frame.inj (d : Frame) : Function.Injective d.f := by
  intro x y e
  ext i
  obtain ⟨j,rfl⟩ := d.π.surjective i
  have h := congrArg (fun x : Space => x j) e
  rcases d.signs j with a|a <;> simpa [apply,a] using h

lemma Frame.add (d : Frame) (x y : Space) : d.f (x+y) = d.f x + d.f y := by
  ext; simp [apply,mul_add]

lemma Frame.axis (d : Frame) (r : ℝ) :
    d.f (r • Rotation.axis (d.π 3)) = (r*d.s 3) • Rotation.axis 3 := by
  ext i
  simp [apply, Rotation.axis, PiLp.single_apply, mul_comm]
  split <;> simp_all

def Frame.comp (d e : Frame) : Frame where
  g := d.g * e.g
  π := d.π.trans e.π
  s i := d.s i * e.s (d.π i)
  signs i := by
    rcases d.signs i with h|h <;> rcases e.signs (d.π i) with u|u <;> simp [h,u]
  act := by
    convert Acts.mul d.act e.act using 1
    ext x i
    simp [mul_assoc]

private def ident : Frame where
  g := 1
  π := Equiv.refl _
  s _ := 1
  signs _ := Or.inl rfl
  act := by
    refine ⟨by simp,by simp,fun x => ?_⟩
    simp

private def minus : Frame where
  g := (-1,1)
  π := Equiv.refl _
  s _ := -1
  signs _ := Or.inr rfl
  act := by
    refine ⟨by simp [Matrix.mem_unitaryGroup_iff],by simp,fun x => ?_⟩
    simp [quaternion]; abel

private def quarter (i j : Ix) (ne : i ≠ j) (g : Spin)
    (a : g.1.val ∈ unitaryGroup (Fin 2) ℂ) (b : g.2.val ∈ unitaryGroup (Fin 2) ℂ)
    (t : Turns g.1 g.2 (planar i j (2*(Real.pi/4)))) : Frame where
  g := g
  π := Equiv.swap i j
  s k := if k = i then -1 else 1
  signs _ := by dsimp; split <;> simp
  act := by
    refine ⟨a,b,fun x => ?_⟩
    rw [← t, show 2*(Real.pi/4) = Real.pi/2 by ring]
    congr 1
    ext k
    by_cases hi : k = i
    · subst k; simp [planar,mulVec,dotProduct]
      rw [Finset.sum_eq_single j] <;> simp [ne.symm] <;> intros <;> contradiction
    by_cases hj : k = j
    · subst k; simp [planar,mulVec,dotProduct,ne.symm]
      rw [Finset.sum_eq_single i] <;> simp [ne] <;> intros <;> contradiction
    simp [planar,mulVec,dotProduct,hi,hj,Equiv.swap_apply_of_ne_of_ne]

lemma frame (i : Ix) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ d : Frame, d.π 3 = i ∧ d.s 3 = s := by
  have e : ∃ d : Frame, d.π 3 = i := by
    let u := Real.pi/4
    let a := quarter 2 3 (by decide) (z u,z u) (zCircle.unitary u) (zCircle.unitary u) (liftZ u)
    let b := quarter 0 2 (by decide) (y u,y u) (yCircle.unitary u) (yCircle.unitary u) (liftY u)
    let c := quarter 1 3 (by decide) (y u,y (-u)) (yCircle.unitary u) (yCircle.unitary (-u)) (liftYNeg u)
    fin_cases i
    · exact ⟨a.comp b,by rfl⟩
    · exact ⟨c,by rfl⟩
    · exact ⟨a,by rfl⟩
    · exact ⟨ident,rfl⟩
  obtain ⟨d,hd⟩ := e
  by_cases h : d.s 3 = s
  · exact ⟨d,hd,h⟩
  · refine ⟨minus.comp d,hd,?_⟩
    change -1 * d.s 3 = s
    rcases hs with rfl|rfl <;> rcases d.signs 3 with a|a <;> simp_all

end
end TargetReconstruction.Rotation.Split
