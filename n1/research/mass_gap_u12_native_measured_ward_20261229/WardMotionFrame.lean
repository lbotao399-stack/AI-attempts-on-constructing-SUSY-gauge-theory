import XuGap.WardMotionPacket

/-! # A genuine derivative for the dual-number computation -/

noncomputable section
open scoped Matrix BigOperators
open Finset
namespace XuGap.Measured.Frame

variable {E I : Type*} [AddCommGroup E] [Module ℂ E] {z : ℝ}

theorem measured_entry {X : Type*} [AddCommGroup X] [Module ℂ X]
    (P : Frame ℂ X E) (h : P.Linear)
    {f r : ℝ → I → X} {df dr : I → X}
    (hf : ∀ i, Moving (fun t => f t i) (df i) z)
    (hr : ∀ i, Moving (fun t => r t i) (dr i) z) (i : I) (a : E) :
    Moving (fun t => P.entry (f t) (r t) i a) (P.entry df dr i a) z := by
  let S : X →ₗ[ℂ] E :=
    { toFun := fun u => P.A u a
      map_add' := by intro u v; rw [h.A_add,LinearMap.add_apply]
      map_smul' := by intro c u; rw [h.A_scale,LinearMap.smul_apply]; rfl }
  let T : X →ₗ[ℂ] E :=
    { toFun := fun u => P.C u a
      map_add' := by intro u v; rw [h.C_add,LinearMap.add_apply]
      map_smul' := by intro c u; rw [h.C_scale,LinearMap.smul_apply]; rfl }
  simp only [entry,LinearMap.add_apply,LinearMap.neg_apply,neg_add_eq_sub]
  exact (((hf i).add (hr i)).map S).sub ((hr i).map T)

variable {J : Type} [Fintype J] {C : Matrix J J ℂ}

theorem varying_pair {u v : ℝ → J → ℂ} {p q : J → ℂ}
    (hu : ∀ i, HasDerivAt (fun t => u t i) (p i) z)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (q i) z) :
    HasDerivAt (fun t => chargePair C (u t) (v t))
      (chargePair C p (v z) + chargePair C (u z) q) z := by
  have hv' (i : J) :
      HasDerivAt (fun t => (v t ᵥ* C) i) ((q ᵥ* C) i) z := by
    simp only [Matrix.vecMul,dotProduct]
    apply HasDerivAt.sum
    intro j _
    exact (hv j).mul_const _
  simp only [chargePair,dotProduct,← sum_add_distrib]
  apply HasDerivAt.sum
  intro i _
  rw [add_comm]
  exact (hv' i).mul (hu i)

theorem varying_packet (P : Frame ℂ (J → ℂ) E) (h : P.Linear) (hp : P.k = chargePair C)
    {f r : ℝ → I → J → ℂ} {n : ℝ → I → I → ℂ} {df dr : I → J → ℂ} {dn : I → I → ℂ}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (df i j) z)
    (hr : ∀ i j, HasDerivAt (fun t => r t i j) (dr i j) z)
    (hn : ∀ i j, HasDerivAt (fun t => n t i j) (dn i j) z)
    {x : ℝ → E} {dx : E} (hx : Moving x dx z) (l : List I) :
    Moving (fun t => packet (P.entry (f t) (r t)) (P.joint (f t) (r t) (n t)) l (x t))
      (Jet.dot (P.jetPacket (f z) (r z) (n z) df dr dn l (x z,dx))) z := by
  apply Moving.packet_path (T := fun t => P.entry (f t) (r t))
    (dT := P.entry df dr) (a := fun t => P.joint (f t) (r t) (n t))
    (da := P.dotJoint (f z) (r z) df dr dn) _ _ hx
  · exact P.measured_entry h (fun i => Moving.coords (hf i)) (fun i => Moving.coords (hr i))
  · intro i j
    simp only [joint,dotJoint,hp]
    exact (varying_pair (hr i) (hf j)).add (hn i j)

#print axioms XuGap.Measured.Frame.measured_entry
#print axioms XuGap.Measured.Frame.varying_pair
#print axioms XuGap.Measured.Frame.varying_packet

end XuGap.Measured.Frame
