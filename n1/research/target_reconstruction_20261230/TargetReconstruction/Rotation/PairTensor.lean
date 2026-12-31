import TargetReconstruction.Rotation.PairLimit
import TargetReconstruction.Rotation.PairTurns

/-! # Covariance and exchange of the two stress insertions -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

variable {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V}
  {n : Fin 4 → Fin 4 → V → ℂ}

abbrev raw (G : Points V) (T : Fin 4 → Fin 4 → V) (i j k l : Fin 4) (x : Space) :=
  G 2 ![x,0] ![T i j,T k l]

private lemma rot (ha : RightAngles o G) {A B : SL2} (hr : RightAngle A B) {R}
    (ht : Turns A B R) (u v : V) {x : Space} (hx : x ≠ 0) :
    G 2 ![x,0] ![u,v] = G 2 ![moved R x,0] ![o.rot (A,B) u,o.rot (A,B) v] := by
  have hz : moved R 0 = 0 := by ext; simp [moved]
  have hq (i : Fin 2) : quaternion (![moved R x,0] i) =
      A.val * quaternion (![x,0] i) * B.valᵀ := by
    fin_cases i
    · exact ht x
    · change quaternion 0 = A.val * quaternion 0 * B.valᵀ
      exact (congrArg quaternion hz).symm.trans (ht _)
  have e := ha.rotation 2 A B hr _ _ (inj hx) hq ![u,v]
  rw [show (fun i => o.rot (A,B) (![u,v] i)) = ![o.rot (A,B) u,o.rot (A,B) v] by
    funext i; fin_cases i <;> rfl] at e
  exact e.symm

private lemma minus : (-1 : SL2).val ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]; simp

private lemma parity (hl : StressLaws o G T S n) (i j : Fin 4) :
    IsNull G (o.par (T i j) - T i j) := by
  have t : Turns (-1) (-1) 1 := by intro x; simp
  have r : RightAngle (-1) (-1) := by
    refine ⟨minus,minus,_,t,fun a b => ?_⟩
    by_cases h : a = b <;> simp [Matrix.one_apply,h]
  simpa [Matrix.one_apply, Ops.par, ite_smul] using hl.tensor _ _ _ r t i j

lemma invert (ha : RightAngles o G) (hl : StressLaws o G T S n) (i j k l : Fin 4)
    {x : Space} (hx : x ≠ 0) : raw G T i j k l x = raw G T i j k l (-x) := by
  have e (y : Space) : moved (-1) y = -y := by ext; simp [moved, Matrix.neg_mulVec]
  have t : Turns (-1) 1 (-1) := by
    intro y
    change quaternion (moved (-1) y) = _
    rw [e, Integration.quat, Integration.quat]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  have r : RightAngle (-1) 1 := by
    refine ⟨minus,by simp,_,t,fun a b => ?_⟩
    by_cases h : a = b <;> simp [Matrix.one_apply,h]
  have d (a b) : IsNull G (o.rot (-1,1) (T a b) - T a b) := by
    simpa [Matrix.one_apply, ite_smul] using hl.tensor _ _ _ r t a b
  unfold raw
  rw [rot ha r t _ _ hx, e, ln (d i j) (neg_ne_zero.mpr hx), rn (d k l) (neg_ne_zero.mpr hx)]

lemma exchange (ha : RightAngles o G) (hl : StressLaws o G T S n) (i j k l : Fin 4)
    {x : Space} (hx : x ≠ 0) : raw G T i j k l x = raw G T k l i j (-x) := by
  let u := T i j
  let v := T k l
  let w := (2 : ℂ)⁻¹ • (o.par u + u)
  have p : o.par (o.par u) = u := by
    change o.rot (-1,-1) (o.rot (-1,-1) u) = _
    rw [← Integration.rotMul]
    simp only [neg_mul_neg, one_mul]
    change o.rot 1 u = _
    simp
  have pw : o.par w = w := by simp [w, p, add_comm]
  have a := ha.even 2 0 1 rfl ![w,v] _ (inj hx) pw
  rw [show ![x, (0 : Space)] ∘ Equiv.swap 0 1 = ![0,x] by
        funext z; fin_cases z <;> simp,
      show ![w,v] ∘ Equiv.swap 0 1 = ![v,w] by funext z; fin_cases z <;> simp,
      shift ha _ _ hx.symm, zero_sub] at a
  have hw : IsNull G (w - u) := by
    intro m z b y hy
    rw [show w - u = (2 : ℂ)⁻¹ • (o.par u - u) by
          dsimp [w]; module, MultilinearMap.map_update_smul, parity hl i j m z b y hy, smul_zero]
  rw [ln hw hx, rn hw (neg_ne_zero.mpr hx)] at a
  exact a.symm

lemma turn (ha : RightAngles o G) (hl : StressLaws o G T S n) {a b : Fin 4}
    (hab : a ≠ b) (i j k l : Fin 4) {x : Space} (hx : x ≠ 0)
    (hy : moved (quarterTurn a b) x ≠ 0) :
    raw G T i j k l x =
    ∑ u, ∑ v, ∑ w, ∑ z, ((quarterTurn a b u i * quarterTurn a b v j *
      quarterTurn a b w k * quarterTurn a b z l : ℝ) : ℂ) *
        raw G T u v w z (moved (quarterTurn a b) x) := by
  obtain ⟨A,B,hr,ht⟩ := lift hab
  let R := quarterTurn a b
  let y := moved R x
  unfold raw
  rw [rot ha hr ht _ _ hx, ln (hl.tensor _ _ _ hr ht i j) hy, rn (hl.tensor _ _ _ hr ht k l) hy]
  change left G y _ (∑ u, ∑ v, ((R u i * R v j : ℝ) : ℂ) • T u v) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  change _ * right G y (T u v) (∑ w, ∑ z, ((R w k * R z l : ℝ) : ℂ) • T w z) = _
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ofReal_mul, mul_assoc]
  rfl

lemma moved_ne {a b : Fin 4} (hab : a ≠ b) {x : Space} (hx : x ≠ 0) :
    moved (quarterTurn a b) x ≠ 0 := by
  obtain ⟨A,B,_,ht⟩ := lift hab
  intro he
  have e : quaternion (moved (quarterTurn a b) x) = _ := ht x
  have h0 : moved (quarterTurn a b) 0 = 0 := by ext; simp [moved]
  rw [he, ← h0, show quaternion (moved (quarterTurn a b) 0) = _ from ht 0] at e
  have cancel (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (A⁻¹).val * (A.val * M * B.valᵀ) * (B⁻¹).valᵀ = M := by
    have d : (A⁻¹).val * A.val = 1 := by change (A⁻¹ * A).val = _; simp
    have c : (B⁻¹).val * B.val = 1 := by change (B⁻¹ * B).val = _; simp
    rw [← mul_assoc, ← mul_assoc, d, one_mul, mul_assoc, ← transpose_mul, c, transpose_one, mul_one]
  have u := congrArg (fun M => (A⁻¹).val * M * (B⁻¹).valᵀ) e
  simp only [cancel] at u
  exact hx (Integration.quatInj u.symm)

end
end TargetReconstruction.Rotation.Pair
