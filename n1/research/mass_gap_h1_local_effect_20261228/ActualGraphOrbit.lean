import XuGap.ActualFieldGraphEffect
import XuGap.Transport
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
omit [CompleteSpace H] in
theorem actualFieldGraphSpace_move (y : Momentum) (F F' : Module.End ℂ S.resolution.smooth)
    (h : ∀ x : S.resolution.smooth, (F' (S.translate y x):H) = S.move y (F x:H))
    {u : GraphSpace H} (hu : u ∈ actualFieldGraphSpace S.resolution.smooth F) :
    graphPair (S.move y u.fst) (S.move y u.snd) ∈ actualFieldGraphSpace S.resolution.smooth F' := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let g : GraphSpace H → GraphSpace H := fun u => graphPair (S.move y u.fst) (S.move y u.snd)
  have hg : Continuous g := (WithLp.prod_continuous_equiv_symm 2 H H).comp
    (((S.move y).continuous.comp E.continuous.fst).prodMk
      ((S.move y).continuous.comp E.continuous.snd))
  have hc : IsClosed (g ⁻¹' (actualFieldGraphSpace S.resolution.smooth F' : Set (GraphSpace H))) :=
    isClosed_closure.preimage hg
  apply closure_minimal _ hc hu
  rintro v ⟨z,rfl⟩
  change graphPair (S.move y z) (S.move y (F z:H)) ∈ actualFieldGraphSpace S.resolution.smooth F'
  rw [← h]
  exact actualFieldGraphSpace_pair S.resolution.smooth F' (S.translate y z)

omit [CompleteSpace H] in
theorem actualGraphOrbit_stable (y : Momentum) (F G F' G' : Module.End ℂ S.resolution.smooth)
    (h : ∀ u v : S.resolution.smooth, ⟪(F u:H),(v:H)⟫_ℂ = ⟪(u:H),(G v:H)⟫_ℂ)
    (h' : ∀ u v : S.resolution.smooth, ⟪(F' u:H),(v:H)⟫_ℂ = ⟪(u:H),(G' v:H)⟫_ℂ)
    (hback : ∀ x : S.resolution.smooth, (F' (S.translate (-y) x):H) = S.move (-y) (F x:H))
    (hforward : ∀ x : S.resolution.smooth, (F (S.translate y x):H) = S.move y (F' x:H))
    (A : H →L[ℂ] H)
    (hs : (actualFieldGraph S.resolution.smooth F' G' S.resolution.dense h').Stable A A) :
    (actualFieldGraph S.resolution.smooth F G S.resolution.dense h).Stable
      (S.transport y A) (S.transport y A) := by
  intro u v huv
  have hb := actualFieldGraphSpace_move S (-y) F F' hback huv
  change graphPair (S.move (-y) u) (S.move (-y) v) ∈ actualFieldGraphSpace S.resolution.smooth F' at hb
  have ha := hs _ _ hb
  have hf := actualFieldGraphSpace_move S y F' F hforward ha
  exact hf

#print axioms XuGap.actualFieldGraphSpace_move
#print axioms XuGap.actualGraphOrbit_stable
end XuGap
