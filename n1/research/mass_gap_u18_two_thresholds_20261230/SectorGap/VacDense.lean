import SectorGap.VacOpen
import SectorGap.VacTranslate

/-!
# From growth just at the vacuum to dense joint range

A functional killing the joint range kills sufficiently distant
translates of each compact word. Positive energy returns the result
to the original word. Only global cyclicity for polynomial states is
used. No cyclicity for any bounded local algebra is assumed.
-/

noncomputable section
namespace SectorGap.Exterior
open Filter Topology Set GoT XuGap Defect
open scoped InnerProductSpace

variable {T : Theory} (h : SYM T)
  (S : JointSpectrum T.H) (tr : ∀ x v, S.U (splitPosition x) v = T.U.trans x v)
  {A B : Module.End ℂ T.U.smooth} (a : Denominator A) (b : Denominator B)
  (ab : Commute A B) (ga : Sparse A T.Ω) (gb : Sparse B T.Ω)
  {V : Set Momentum} (hv : IsCompact V) (ca : Outside (T := T) V A) (cb : Outside (T := T) V B)

include h S tr a b ab ga gb hv ca cb

theorem annihilate (f : T.H →L[ℂ] ℂ) (zero : ∀ w, f ((A*B) w : T.H) = 0)
    (v : T.U.smooth) (mem : v ∈ T.localVectors) : f v = 0 := by
  induction mem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l,hl,rfl⟩ := hw
    obtain ⟨x,hx⟩ := remote_word l hl hv
    apply from_open S f (word T l) (x := x)
    filter_upwards [hx] with u hu
    rw [tr]
    exact pair_zero a b ab (f.comp T.U.smooth.subtypeL) zero
      (grow h a ga ca u l hl hu) (grow h b gb cb u l hl hu)
  | zero => simp
  | add x y _ _ ex ey => rw [Submodule.coe_add,map_add,ex,ey,add_zero]
  | smul r x _ ex => rw [Submodule.coe_smul,map_smul,ex,smul_zero]

theorem dense (total : Dense (T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth))) :
    DenseRange (fun z : T.U.smooth => ((A*B) z : T.H)) := by
  let R : T.U.smooth →ₗ[ℂ] T.H := T.U.smooth.subtype.comp (A*B)
  change Dense (LinearMap.range R : Set T.H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro v hv'
  rw [Submodule.mem_bot]
  have ann := ((LinearMap.range R).mem_orthogonal' v).mp hv'
  let f := innerSL ℂ v
  have z : ∀ w, f ((A*B) w : T.H) = 0 := fun w => ann _ ⟨w,rfl⟩
  have sub : T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth) ⊆ {x | f x = 0} := by
    rintro _ ⟨w,hw,rfl⟩
    exact annihilate h S tr a b ab ga gb hv ca cb f z w hw
  have final : f v = 0 :=
    closure_minimal sub (isClosed_eq f.continuous continuous_const) (total v)
  exact inner_self_eq_zero.mp final

#print axioms SectorGap.Exterior.annihilate
#print axioms SectorGap.Exterior.dense
end SectorGap.Exterior
