import XuGap.ActualGraphOrbit
import XuGap.ActualFieldGraphEffect
import XuGap.MovingGraph
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
omit [CompleteSpace H] in
theorem actualGraphMove_inverse (y : Momentum) (x : H) :
    S.move y (S.move (-y) x)=x := by
  rw [← ContinuousLinearMap.mul_apply,← S.move_add,add_neg_cancel,S.move_zero,
    ContinuousLinearMap.one_apply]

omit [CompleteSpace H] in
theorem actualGraphMove_scaled (y : Momentum) (F G F' G' : Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (h' : ∀ x y : S.resolution.smooth, ⟪(F' x:H),(y:H)⟫_ℂ=⟪(x:H),(G' y:H)⟫_ℂ)
    (hmove : ∀ x : S.resolution.smooth, (F' (S.translate y x):H)=S.move y (F x:H))
    (t : ℝ) (u : GraphSpace H)
    (hu : u ∈ (actualFieldGraph S.resolution.smooth F G S.resolution.dense h).scaledGraph t) :
    graphAction (S.move y) (S.move y) u ∈
      (actualFieldGraph S.resolution.smooth F' G' S.resolution.dense h').scaledGraph t := by
  have a := actualFieldGraphSpace_move S y F F' hmove hu
  change graphPair (S.move y u.fst) (S.move y ((t:ℂ) • u.snd)) ∈
    actualFieldGraphSpace S.resolution.smooth F' at a
  rw [map_smul] at a
  exact a

theorem actualGraphEffect_orbit (y : Momentum) (F G F' G' : Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (h' : ∀ x y : S.resolution.smooth, ⟪(F' x:H),(y:H)⟫_ℂ=⟪(x:H),(G' y:H)⟫_ℂ)
    (hforward : ∀ x : S.resolution.smooth, (F' (S.translate y x):H)=S.move y (F x:H))
    (hback : ∀ x : S.resolution.smooth, (F (S.translate (-y) x):H)=S.move (-y) (F' x:H))
    (t : ℝ) :
    (actualFieldGraph S.resolution.smooth F' G' S.resolution.dense h').effect t =
      S.transport y ((actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t) := by
  let Q := actualFieldGraph S.resolution.smooth F G S.resolution.dense h
  let Q' := actualFieldGraph S.resolution.smooth F' G' S.resolution.dense h'
  let U := S.move y
  let V := S.move (-y)
  have he (u : GraphSpace H) : Q'.proj t u =
      graphAction U U (Q.proj t (graphAction V V u)) := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    · exact actualGraphMove_scaled S y F G F' G' h h' hforward t _
        (Q.proj_mem t (graphAction V V u))
    · intro w hw
      have hw' := actualGraphMove_scaled S (-y) F' G' F G h' h hback t w hw
      have hr := Q.proj_orth t (graphAction V V u) (graphAction V V w) hw'
      rw [inner_sub_left,WithLp.prod_inner_apply,WithLp.prod_inner_apply] at hr ⊢
      change ⟪u.fst,w.fst⟫_ℂ + ⟪u.snd,w.snd⟫_ℂ -
        (⟪U (Q.proj t (graphAction V V u)).fst,w.fst⟫_ℂ+
          ⟪U (Q.proj t (graphAction V V u)).snd,w.snd⟫_ℂ)=0
      change ⟪V u.fst,V w.fst⟫_ℂ + ⟪V u.snd,V w.snd⟫_ℂ -
        (⟪(Q.proj t (graphAction V V u)).fst,V w.fst⟫_ℂ+
          ⟪(Q.proj t (graphAction V V u)).snd,V w.snd⟫_ℂ)=0 at hr
      dsimp only [U,V] at hr ⊢
      rw [S.move_inner,S.move_inner]
      have ha (a b : H) : ⟪S.move (-y) a,S.move (-y) b⟫_ℂ=⟪a,b⟫_ℂ := by
        rw [S.move_inner,neg_neg,actualGraphMove_inverse]
      rw [ha,ha] at hr
      exact hr
  apply ContinuousLinearMap.ext
  intro x
  change (Q'.proj t (graphPair 0 x)).snd =
    S.move y (Q.effect t (S.move (-y) x))
  rw [he]
  change U (Q.proj t (graphPair (V 0) (V x))).snd = _
  rw [map_zero]
  rfl

#print axioms XuGap.actualGraphMove_inverse
#print axioms XuGap.actualGraphMove_scaled
#print axioms XuGap.actualGraphEffect_orbit
end XuGap
