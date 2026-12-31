import TargetReconstruction.Rotation.IntegrateDeriv
import TargetReconstruction.Rotation.IntegrateGenerate

/-! # Integration of infinitesimal covariance to all unitary rotations -/

namespace TargetReconstruction.Rotation
open Matrix Paper
noncomputable section

namespace Integration

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {a b : ℝ → SL2} {ρ σ : Fin 4}
  {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}

private lemma plane (h : RightAngles o G) (l : StressLaws o G T S n)
    (ne : ρ ≠ σ) (ha : Circle a) (hb : Circle b)
    (turn : ∀ t, Turns (a t) (b t) (planar ρ σ t))
    (zero : ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x →
      infinitesimal G S ρ σ x u = 0) (t : ℝ) : Sym o G (a t) (b t) := by
  have act (s : ℝ) (x : Space) :
      quaternion (move ρ σ s x) = (a s).val * quaternion x * (b s).valᵀ :=
    turn s x
  have add (s r : ℝ) (x : Space) :
      move ρ σ (s+r) x = move ρ σ s (move ρ σ r x) := by
    apply quatInj
    rw [act, ha.add, hb.add]
    exact (compose (act s) (act r) x).symm
  have inj (r : ℝ) : Function.Injective (move ρ σ r) := by
    apply Function.LeftInverse.injective (g := move ρ σ (-r))
    intro x
    rw [← add, neg_add_cancel, moveZero ne]
  refine ⟨move ρ σ t, inj t, act t, ?_⟩
  intro k x u hx
  let f := fun r : ℝ => G k (fun j => move ρ σ r (x j))
    (fun j => o.rot (a r,b r) (u j))
  have df (r : ℝ) : HasDerivAt f 0 r := by
    let X := fun j => move ρ σ r (x j)
    let U := fun j => o.rot (a r,b r) (u j)
    have ix : Function.Injective X := (inj r).comp hx
    have d := atZero h l ne ha hb turn ix U
    rw [zero k X U ix] at d
    have shift : HasDerivAt (fun s => f (s+r)) 0 0 := by
      simpa only [f, add, ha.add, hb.add, rotMul, X, U] using! d
    have back := HasDerivAt.comp_sub_const (f := fun s => f (s+r)) r r
      (show HasDerivAt (fun s => f (s+r)) 0 (r-r) by simpa using shift)
    simpa only [sub_add_cancel] using! back
  have c := is_const_of_deriv_eq_zero (fun r => (df r).differentiableAt)
    (fun r => (df r).deriv) t 0
  have one (v : V) : o.rot (a 0,b 0) v = v := by
    rw [ha.zero, hb.zero]
    change o.rot 1 v = v
    rw [map_one]
    rfl
  simpa only [f, moveZero ne, one] using c

end Integration

open Integration

theorem rotationFromInfinitesimal : RotationFromInfinitesimal := by
  intro V _ _ o G T S n h l zero
  apply h.toEuclidean
  intro k A B ha hb x x' hx e u
  have all : Sym o G A B := by
    refine generate ?_ ha hb
    intro ρ σ a b ne ca cb turn t
    have half (s : ℝ) : Turns (a (s/2)) (b (s/2)) (planar ρ σ s) := by
      simpa only [show 2*(s/2) = s by ring] using turn (s/2)
    have p := plane h l ne ca.half cb.half half (zero ρ σ ne) (2*t)
    simpa only [show 2*t/2 = t by ring] using p
  obtain ⟨R, _, act, cov⟩ := all
  have eq : x' = fun j => R (x j) := funext fun j => quatInj ((e j).trans (act (x j)).symm)
  rw [eq]
  exact cov k x u hx

end
end TargetReconstruction.Rotation
