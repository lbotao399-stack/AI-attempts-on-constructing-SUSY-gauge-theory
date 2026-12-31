import TargetReconstruction.LabelTurns.Nodes

/-!
The coordinate turns generate both unitary factors by Euler decomposition.
We first propagate preservation of null labels, then use it in the product
rule for the adjoint identity.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex Rotation.Integration
open scoped ComplexConjugate
noncomputable section

private lemma generatePairs (P : SL2 → SL2 → Prop)
    (mul : ∀ {A B C D}, P A B → P C D → P (A*C) (B*D))
    (planes : ∀ {ρ σ : Fin 4} {a b : ℝ → SL2}, ρ ≠ σ → Circle a → Circle b →
      (∀ t, Turns (a t) (b t) (planar ρ σ (2*t))) → ∀ t, P (a t) (b t))
    {A B : SL2} (ha : A.val ∈ unitaryGroup (Fin 2) ℂ)
    (hb : B.val ∈ unitaryGroup (Fin 2) ℂ) : P A B := by
  have separate {a : ℝ → SL2} (c : Circle a) (p : ∀ t, P (a t) (a t))
      (q : ∀ t, P (a t) (a (-t))) (t : ℝ) : P (a t) 1 ∧ P 1 (a t) := by
    have d : t/2 + t/2 = t := by ring
    constructor
    · simpa only [← c.add,d,add_neg_cancel,c.zero] using mul (p (t/2)) (q (t/2))
    · simpa only [neg_neg,← c.add,d,add_neg_cancel,c.zero] using mul (p (t/2)) (q (-(t/2)))
  have zz := planes (ρ := 2) (σ := 3) (by decide) zCircle zCircle liftZ
  have zn := planes (ρ := 0) (σ := 1) (by decide) zCircle.neg zCircle liftZNeg
  have yy := planes (ρ := 0) (σ := 2) (by decide) yCircle yCircle liftY
  have yn := planes (ρ := 1) (σ := 3) (by decide) yCircle yCircle.neg liftYNeg
  have hz := separate zCircle zz (fun t => by simpa only [neg_neg] using zn (-t))
  have hy := separate yCircle yy yn
  obtain ⟨r,s,t,rfl⟩ := euler A ha
  obtain ⟨u,v,w,rfl⟩ := euler B hb
  have l := mul (mul (hz r).1 (hy s).1) (hz t).1
  have m := mul (mul (hz u).2 (hy v).2) (hz w).2
  simpa only [one_mul,mul_one] using mul l m

private def bar : SL2 →* SL2 := SpecialLinearGroup.map (starRingEnd ℂ)

private lemma barUnit {A : SL2} (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    (bar A).val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => conj (m i j))
    (Matrix.mem_unitaryGroup_iff.mp h)
  change ((A.val.map conj) * star (A.val.map conj)) i j = _
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite] using e

theorem groupNode : GroupNode := by
  intro V _ _ o G planes
  let N := fun A B : SL2 => ∀ v, IsNull G v → IsNull G (o.rot (A,B) v)
  have null {A B : SL2} (ha : A.val ∈ unitaryGroup (Fin 2) ℂ)
      (hb : B.val ∈ unitaryGroup (Fin 2) ℂ) : N A B := by
    refine generatePairs N ?_ ?_ ha hb
    · intro A B C D r s v hv
      rw [rotMul]
      exact r _ (s _ hv)
    · intro ρ σ a b ne ca cb ht t
      exact (planes ρ σ a b ne ca cb ht t).1
  intro A B ha hb
  let P := fun A B : SL2 => A.val ∈ unitaryGroup (Fin 2) ℂ ∧
    B.val ∈ unitaryGroup (Fin 2) ℂ ∧ Good o G A B
  suffices P A B from this.2.2
  refine generatePairs P ?_ ?_ ha hb
  · rintro A B C D ⟨a,b,p⟩ ⟨c,d,q⟩
    have ac : (A*C).val ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup _ _).mul_mem a c
    have bd : (B*D).val ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup _ _).mul_mem b d
    refine ⟨ac,bd,null ac bd,?_⟩
    intro A' B' e f v
    rw [show A' = bar (B*D) from Subtype.ext e, show B' = bar (A*C) from Subtype.ext f,
      map_mul, map_mul, rotMul, rotMul]
    have h := p.2 (bar B) (bar A) rfl rfl (o.rot (C,D) v)
    have k := null (barUnit b) (barUnit a) _ (q.2 (bar D) (bar C) rfl rfl v)
    rw [map_sub] at k
    intro n i w x hx
    specialize h n i w x hx
    specialize k n i w x hx
    simp only [MultilinearMap.map_update_sub, sub_eq_zero] at h k ⊢
    exact h.trans k
  · intro ρ σ a b ne ca cb ht t
    exact ⟨ca.unitary t, cb.unitary t, planes ρ σ a b ne ca cb ht t⟩

end
end TargetReconstruction.LabelTurns
