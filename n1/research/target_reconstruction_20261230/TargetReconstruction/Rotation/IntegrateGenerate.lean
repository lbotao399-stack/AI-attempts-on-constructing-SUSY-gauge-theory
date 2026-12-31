import TargetReconstruction.Rotation.IntegrateLifts
import TargetReconstruction.Rotation.IntegrateEuler

/-! # Generation of the two unitary factors by coordinate planes -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

/-- A symmetry together with the existence of its action on points. -/
def Sym (o : Ops V) (G : Points V) (A B : SL2) : Prop :=
  ∃ R : Space → Space, Function.Injective R ∧
    (∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ) ∧
    ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x →
      G k (fun j => R (x j)) (fun j => o.rot (A,B) (u j)) = G k x u

lemma compose {A B C D : SL2} {R U : Space → Space}
    (r : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ)
    (s : ∀ x, quaternion (U x) = C.val * quaternion x * D.valᵀ) (x : Space) :
    quaternion (R (U x)) = (A*C).val * quaternion x * (B*D).valᵀ := by
  rw [r, s]
  change _ = (A.val * C.val) * quaternion x * (B.val * D.val)ᵀ
  rw [transpose_mul]
  simp only [mul_assoc]

lemma rotMul (o : Ops V) (A B C D : SL2) (v : V) :
    o.rot (A*C,B*D) v = o.rot (A,B) (o.rot (C,D) v) := by
  change o.rot ((A,B) * (C,D)) v = _
  rw [map_mul]
  rfl

lemma Sym.mul {A B C D : SL2} (r : Sym o G A B) (s : Sym o G C D) :
    Sym o G (A*C) (B*D) := by
  obtain ⟨R, hR, eR, r⟩ := r
  obtain ⟨U, hU, eU, s⟩ := s
  refine ⟨R ∘ U, hR.comp hU, compose (R := R) (U := U) eR eU, ?_⟩
  intro k x u hx
  simp only [Function.comp_apply, rotMul]
  exact (r k (fun i => U (x i)) (fun i => o.rot (C,D) (u i)) (hU.comp hx)).trans
    (s k x u hx)

private lemma separate {a : ℝ → SL2} (c : Circle a)
    (p : ∀ t, Sym o G (a t) (a t)) (q : ∀ t, Sym o G (a t) (a (-t))) (t : ℝ) :
    Sym o G (a t) 1 ∧ Sym o G 1 (a t) := by
  have d : t/2 + t/2 = t := by ring
  constructor
  · simpa only [← c.add,d,add_neg_cancel,c.zero] using (p (t/2)).mul (q (t/2))
  · simpa only [neg_neg,← c.add,d,add_neg_cancel,c.zero] using (p (t/2)).mul (q (-(t/2)))

lemma generate (planes : ∀ {ρ σ : Fin 4} {a b : ℝ → SL2}, ρ ≠ σ → Circle a → Circle b →
    (∀ t, Turns (a t) (b t) (planar ρ σ (2*t))) → ∀ t, Sym o G (a t) (b t))
    {A B : SL2} (ha : A.val ∈ unitaryGroup (Fin 2) ℂ) (hb : B.val ∈ unitaryGroup (Fin 2) ℂ) :
    Sym o G A B := by
  have zz := planes (ρ := 2) (σ := 3) (by decide) zCircle zCircle liftZ
  have zn := planes (ρ := 0) (σ := 1) (by decide) zCircle.neg zCircle liftZNeg
  have yy := planes (ρ := 0) (σ := 2) (by decide) yCircle yCircle liftY
  have yn := planes (ρ := 1) (σ := 3) (by decide) yCircle yCircle.neg liftYNeg
  have hz := separate zCircle zz (fun t => by simpa only [neg_neg] using zn (-t))
  have hy := separate yCircle yy yn
  obtain ⟨r,s,t,rfl⟩ := euler A ha
  obtain ⟨u,v,w,rfl⟩ := euler B hb
  have l := ((hz r).1.mul (hy s).1).mul (hz t).1
  have m := ((hz u).2.mul (hy v).2).mul (hz w).2
  simpa only [one_mul,mul_one] using l.mul m

end
end TargetReconstruction.Rotation.Integration

