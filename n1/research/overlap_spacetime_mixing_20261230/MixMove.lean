import MixWeak

/-!
# Weak limits are fixed by asymptotic displacements of small Lorentz transformations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {F : Filter ι}

theorem moving (U : PoincareRep H) {d : ι → E4} {a : E4}
    (h : Tendsto d F (𝓝 a)) {w : ι → H} {y : H} (k : Tendsto w F (𝓝 y)) :
    Tendsto (fun i => U.trans (d i) (w i)) F (𝓝 (U.trans a y)) := by
  apply ((U.trans_continuous y).continuousAt.tendsto.comp h).congr_dist
  simp only [Function.comp_apply,LinearIsometryEquiv.dist_map]
  simpa using (tendsto_const_nhds (x := y) (f := F)).dist k

theorem shift_pair (U : PoincareRep H) (x : E4) (A : SL2) (v w : H) :
    ⟪U.trans x (U.lor A v),U.trans (-(lorentz A x - x)) (U.lor A w)⟫_ℂ =
      ⟪U.trans x v,w⟫_ℂ := by
  rw [← Smear.trans_neg_inner,← U.trans_add,sub_add_cancel,← U.covariant,
    LinearIsometryEquiv.inner_map_map]

theorem displacement [F.NeBot] (U : PoincareRep H) (v z : H) {X : ι → E4}
    (q : Weak F (fun i => U.trans (X i) v) z) {A : ι → SL2}
    (h : Tendsto A F (𝓝 1)) {d : E4}
    (k : Tendsto (fun i => lorentz (A i) (X i) - X i) F (𝓝 d)) :
    U.trans d z = z := by
  apply ext_inner_right ℂ
  intro w
  rw [Smear.trans_neg_inner]
  have r (u : H) : Tendsto (fun i => U.lor (A i) u) F (𝓝 u) := by
    simpa using ((U.lor_continuous u).continuousAt.tendsto.comp h)
  have a := move_test q (C := ‖v‖) (fun i => (U.trans (X i)).norm_map v |>.le)
    (moving U k.neg (r w))
  have b := ((r v).dist (tendsto_const_nhds (x := v))).mul_const ‖w‖
  rw [dist_self,zero_mul] at b
  refine tendsto_nhds_unique (a.congr_dist ?_) (q w)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b
  filter_upwards with i
  rw [← shift_pair U (X i) (A i) v w,dist_eq_norm,← inner_sub_left]
  apply (norm_inner_le_norm _ _).trans
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,← dist_eq_norm,
    LinearIsometryEquiv.dist_map,dist_comm]

#print axioms SpacetimeMixing.moving
#print axioms SpacetimeMixing.shift_pair
#print axioms SpacetimeMixing.displacement
end SpacetimeMixing
