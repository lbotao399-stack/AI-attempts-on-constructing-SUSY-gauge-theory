import TargetReconstruction.Bounds.EnlargeMap
import TargetReconstruction.Periodic.PointGeometry
import TargetReconstruction.Rotation.SplitFrame
import TargetReconstruction.Rotation.TailSigns

/-! # Evaluation onto the raw labels -/

namespace TargetReconstruction.Bounds
open Paper Matrix
noncomputable section
namespace Enlarge
open Rotation.Split

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def IntegralEntries (M : Mat) : Prop := ∀ i j, ∃ n : ℤ, M i j = n

lemma integral_entries {M : Mat} (h : ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1) :
    IntegralEntries M := by
  intro i j
  rcases h i j with e | e | e
  · exact ⟨0, by simpa using e⟩
  · exact ⟨1, by simpa using e⟩
  · exact ⟨-1, by simpa using e⟩

lemma IntegralEntries.mul {M L : Mat} (h : IntegralEntries M) (k : IntegralEntries L) :
    IntegralEntries (M * L) := by
  intro i j
  choose m hm using h i
  choose n hn using fun l => k l j
  exact ⟨∑ l, m l * n l, by simp only [Matrix.mul_apply, hm, hn, Int.cast_sum, Int.cast_mul]⟩

lemma signed_entries {A B : SL2} {M : Mat} (t : Turns A B M) (h : IntegralEntries M)
    (i j : Fin 4) : M i j = 0 ∨ M i j = 1 ∨ M i j = -1 := by
  let x : Space := EuclideanSpace.single j 1
  let y : Space := WithLp.toLp 2 (M *ᵥ x.ofLp)
  have e : quaternion y = A.val * quaternion x * B.valᵀ := t x
  have d := congrArg Matrix.det e
  rw [Periodic.Point.quat_det, det_mul, det_mul, det_transpose, A.property, B.property,
    one_mul, mul_one, Periodic.Point.quat_det, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_inj] at d
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ ≤ 1 := by nlinarith
  have c : y i = M i j := by
    change (M *ᵥ x.ofLp) i = _
    simp [x, Matrix.mulVec, dotProduct, PiLp.single_apply]
  have b : |y i| ≤ 1 := (PiLp.norm_apply_le y i).trans hy
  obtain ⟨n,hn⟩ := h i j
  rw [c, hn] at b
  have bn : -1 ≤ n ∧ n ≤ 1 := by
    rw [← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ) (m := n)]
    simpa only [Int.cast_neg, Int.cast_one] using abs_le.mp b
  rw [hn]
  exact_mod_cast (show n = 0 ∨ n = 1 ∨ n = -1 by omega)

lemma angle_one : RightAngle 1 1 := by
  refine ⟨by simp, by simp, 1, fun x => by simp, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma angle_mul {g h : G} (a : RightAngle g.1 g.2) (b : RightAngle h.1 h.2) :
    RightAngle (g*h).1 (g*h).2 := by
  obtain ⟨u,v,M,t,s⟩ := a
  obtain ⟨w,z,L,r,k⟩ := b
  have am : Acts g (fun x => WithLp.toLp 2 (M *ᵥ x.ofLp)) := ⟨u,v,t⟩
  have al : Acts h (fun x => WithLp.toLp 2 (L *ᵥ x.ofLp)) := ⟨w,z,r⟩
  have d := am.mul al
  have p : Turns (g*h).1 (g*h).2 (M*L) := by
    intro x
    rw [← Matrix.mulVec_mulVec]
    exact d.2.2 x
  exact ⟨d.1,d.2.1,M*L,p,signed_entries p ((integral_entries s).mul (integral_entries k))⟩

def angles : Submonoid G where
  carrier := {g | RightAngle g.1 g.2}
  one_mem' := angle_one
  mul_mem' := angle_mul

lemma angle (a : angles) : RightAngle a.val.1 a.val.2 := a.property

/-- Two lifts of one matrix differ by a lift of the identity. -/
instance : Finite angles := by
  obtain ⟨Γ,hΓ,_⟩ := Rotation.Tail.exists_signs
  choose M t s using fun a : angles => (angle a).2.2
  have act (a : angles) : Acts a.val (fun x => WithLp.toLp 2 (M a *ᵥ x.ofLp)) :=
    ⟨(angle a).1,(angle a).2.1,t a⟩
  apply Finite.of_finite_univ
  apply Set.Finite.of_finite_fibers (fun a : angles => fun i j => M a i j)
  · apply (Set.Finite.pi (fun _ : Fin 4 => Set.Finite.pi (fun _ : Fin 4 =>
      ((Set.finite_singleton (-1 : ℝ)).insert 1).insert 0))).subset
    rintro _ ⟨a,_,rfl⟩ i _ j _
    exact s a i j
  · rintro _ ⟨a,_,rfl⟩
    let f : angles → Rotation.Tail.Lift := fun b => (a.val⁻¹ * b.val, fun _ => 1)
    refine Set.Finite.of_injOn (f := f) ?_ ?_ Γ.finite_toSet
    · rintro b ⟨_,e⟩
      have eq : M b = M a := by
        ext i j
        exact congrFun (congrFun (show (fun i j => M b i j) = fun i j => M a i j from e) i) j
      have d := (act a).div (act b) (v := id) (fun x => by simp only [id, eq])
      apply (hΓ (f b)).mpr
      refine ⟨fun _ => Or.inl rfl, d.1,d.2.1, fun y => ?_⟩
      change quaternion (WithLp.toLp 2 (diagonal (fun _ => (1 : ℝ)) *ᵥ y.ofLp)) = _
      rw [show diagonal (fun _ : Fin 4 => (1 : ℝ)) = 1 from rfl, one_mulVec]
      exact d.2.2 y
    · intro b _ c _ e
      exact Subtype.ext (mul_left_cancel (congrArg Prod.fst e))

instance : Fintype angles := Fintype.ofFinite _

open MvPolynomial

/-- Interpolate the indicator of the identity on the right angles. -/
lemma delta_poly : ∃ q : Poly, eval (entry 1) q = 1 ∧
    ∀ a : angles, a ≠ 1 → eval (entry a.val) q = 0 := by
  classical
  have sep (a : angles) : ∃ q : Poly, eval (entry 1) q = 1 ∧
      (a ≠ 1 → eval (entry a.val) q = 0) := by
    by_cases ha : a = 1
    · exact ⟨1, map_one _, fun h => (h ha).elim⟩
    obtain ⟨i,hi⟩ : ∃ i, entry 1 i ≠ entry a.val i := by
      by_contra! h
      exact ha (Subtype.ext (entry_inj (funext h)).symm)
    refine ⟨(X i - C (entry a.val i)) * C (entry 1 i - entry a.val i)⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_sub, eval_X, eval_C, mul_inv_cancel₀ (sub_ne_zero.mpr hi)]
    · intro _
      simp
  choose q e z using sep
  refine ⟨∏ a, q a, by simp [e], fun a ha => ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (z a ha)

lemma regular_sum {R : Type} [AddCommGroup R] [Module ℂ R] {ι : Type}
    (s : Finset ι) (f : ι → G → R) (h : ∀ i, Regular (f i)) :
    Regular (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact regular_const 0
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
variable (X : RawArray p N Z)

def ev : labels X →ₗ[ℂ] X.R where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma turn_mul (a b : angles) :
    X.turn (a*b).val = X.turn a.val * X.turn b.val :=
  X.turn_mul _ _ _ _ (angle a) (angle b)

lemma turn_one : X.turn 1 = 1 := by
  have e := turn_mul X 1 1
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

lemma onto : Function.Surjective (ev X) := by
  classical
  intro r
  obtain ⟨q,hq,hz⟩ := delta_poly
  let F (a : angles) (g : G) := eval (entry (a.val*g)) q • (X.turn a.val)⁻¹ • r
  have hf : Regular (∑ a, F a) := regular_sum _ F (fun a => regular_eval q a.val _)
  refine ⟨⟨∑ a, F a, hf, ?_⟩, ?_⟩
  · intro b hb x
    let c : angles := ⟨b,hb⟩
    have bij : Function.Bijective (fun a : angles => a*c) := by
      apply Finite.injective_iff_bijective.mp
      intro i j h
      exact Subtype.ext (mul_right_cancel (show i.val * c.val = j.val * c.val from
        congrArg Subtype.val h))
    simp only [Finset.sum_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.ofBijective _ bij) _ _ fun a => ?_
    change F a (c.val*x) = X.turn c.val • F (a*c) x
    unfold F
    rw [linear_turn X c.val hb, turn_mul, _root_.mul_inv_rev, mul_smul, smul_inv_smul]
    simp only [Submonoid.coe_mul, mul_assoc]
  · change (∑ a, F a) 1 = r
    rw [Finset.sum_apply, Fintype.sum_eq_single (1 : angles)]
    · change eval (entry (1*1)) q • (X.turn 1)⁻¹ • r = r
      rw [one_mul, hq, turn_one, inv_one, one_smul, one_smul]
    · intro a ha
      unfold F
      rw [mul_one, hz a ha, zero_smul]

lemma covers : Covers X (ops X) (ev X) where
  onto := onto X
  rot A B h v := by
    change v.val (1 * (A,B)) = X.turn (A,B) • v.val 1
    rw [one_mul]
    simpa only [mul_one] using v.property.2 (A,B) h 1
  star v := by
    change X.θ • v.val (flipBar 1) = X.θ • v.val 1
    rw [map_one]
  star_star v := by
    apply Subtype.ext
    funext x
    change X.θ • X.θ • v.val (flipBar (flipBar x)) = v.val x
    rw [flip_twice, smul_smul, X.θ_sq, one_smul]
  star_rot A B A' B' h k v := by
    have e : (A',B') = flipBar (A,B) := Prod.ext (Subtype.ext h) (Subtype.ext k)
    apply Subtype.ext
    funext x
    change X.θ • v.val (flipBar x * (A,B)) = X.θ • v.val (flipBar (x * (A',B')))
    rw [e, map_mul, flip_twice]

end Enlarge

theorem enlargeNode : EnlargeNode := by
  intro p N Z X
  exact ⟨Enlarge.labels X, inferInstance, inferInstance, Enlarge.ops X, Enlarge.ev X,
    Enlarge.covers X⟩

end
end TargetReconstruction.Bounds
