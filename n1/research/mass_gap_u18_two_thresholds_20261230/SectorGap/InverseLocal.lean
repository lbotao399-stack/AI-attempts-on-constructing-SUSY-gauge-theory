import SectorGap.InverseWeak
import SectorGap.VacField

/-!
# Polynomial inverse tests at the vacuum imply strong graded locality

Translate one spectator word away from both supports. Either of the
two scalar tests can be used for each denominator. Only positive
translation spectrum is used in returning the result to the word.
-/

noncomputable section
open Filter Topology Set GoT GoT.Ward XuGap
open scoped InnerProductSpace
namespace SectorGap.Inverse
open Defect Exterior

variable {T : Theory} (h : SYM T)

include h in
theorem distant {D : Module.End ℂ T.U.smooth} {V : Set Momentum}
    (c : Outside (T := T) V D) (u : E4) (l : List (T.L × Test))
    (hl : ∀ p ∈ l, HasCompactSupport ⇑p.2)
    (far : ∀ p ∈ l, apart (translated u (tsupport p.2)) V) :
    Carries D T.Ω (offset T u (word T l)) := by
  induction l with
  | nil =>
    have e : offset T u T.Ω = T.Ω := Subtype.ext (h.vacuum_trans _)
    simpa only [word,List.map_nil,List.prod_nil,Module.End.one_apply,e] using
      (show Carries D T.Ω T.Ω from start _ _)
  | cons p l ih =>
    obtain ⟨g,hg,sub,shift⟩ := translated_test u p.2 (hl p List.mem_cons_self)
    have eq : offset T u (word T (p::l)) = T.field p.1 g (offset T u (word T l)) := by
      apply Subtype.ext
      exact h.field_trans p.1 u p.2 g shift (word T l)
    rw [eq]
    have b := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => far q (List.mem_cons_of_mem _ hq))
    exact b.add_letter (c p.1 g hg (fun y hy => far p List.mem_cons_self y (sub hy)))
      (Z := T.field (T.star p.1) (GoT.cj g))
      (fun y v => h.field_star p.1 g _ (GoT.cj_apply g) v y)

variable (S : JointSpectrum T.H) (tr : ∀ x v, S.U (splitPosition x) v = T.U.trans x v)
  {A B : Module.End ℂ T.U.smooth} (a : Denominator A) (b : Denominator B)
  (ab : Commute A B) (ga : EitherTest A T.Ω) (gb : EitherTest B T.Ω)
  {V : Set Momentum} (hv : IsCompact V) (ca : Outside (T := T) V A) (cb : Outside (T := T) V B)

include h S tr a b ab ga gb hv ca cb in
theorem dense (total : Dense (T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth))) :
    DenseRange (fun z : T.U.smooth => ((A*B) z : T.H)) := by
  have core : Dense (T.U.smooth : Set T.H) := total.mono (by
    rintro _ ⟨w,_,rfl⟩
    exact w.2)
  let R : T.U.smooth →ₗ[ℂ] T.H := T.U.smooth.subtype.comp (A*B)
  change Dense (LinearMap.range R : Set T.H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro y hy
  rw [Submodule.mem_bot]
  have ann := ((LinearMap.range R).mem_orthogonal' y).mp hy
  let f := innerSL ℂ y
  have z : ∀ w, ⟪y,((A*B) w : T.H)⟫_ℂ = 0 := fun w => ann _ ⟨w,rfl⟩
  have sub : T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth) ⊆ {x | f x = 0} := by
    rintro _ ⟨v,hv',rfl⟩
    change f (v : T.H) = 0
    induction hv' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l,hl,rfl⟩ := hw
      obtain ⟨x,hx⟩ := remote_word l hl hv
      apply from_open S f (word T l) (x := x)
      filter_upwards [hx] with u hu
      rw [tr]
      exact both core a b ab ga gb (distant h ca u l hl hu) (distant h cb u l hl hu) z
    | zero => simp
    | add x y _ _ ex ey => rw [Submodule.coe_add,map_add,ex,ey,add_zero]
    | smul r x _ ex => rw [Submodule.coe_smul,map_smul,ex,smul_zero]
  have final : f y = 0 :=
    closure_minimal sub (isClosed_eq f.continuous continuous_const) (total y)
  exact inner_self_eq_zero.mp final

end SectorGap.Inverse

namespace SectorGap.WordRange
open Defect Inverse

variable {T : Theory} (h : SYM T) (M : Model T)

/-- For a hard field the scalar residual moment test can replace
growth of the raw powers. No moment of a spectator is an input. -/
def ScalarTests (T : Theory) : Prop :=
  ∀ (p : Bool) (V : T.L) (z : ℂ) (f : Test), HasCompactSupport ⇑f →
    Defect.Read (positive T p V z f) T.Ω ∨ Fourth (positive T p V z f) T.Ω

theorem Vacuum.tests (h : Vacuum T) : ScalarTests T :=
  fun p V z f hf => Or.inl (h p V z f hf)

include h M in
theorem moments_of_tests (t : ScalarTests T) : Moments T := by
  intro p q V W z w f g hf hg sp
  have cost (r : Bool) (U : T.L) (b : ℂ) (k : Test) (hk : HasCompactSupport ⇑k) :
      EitherTest (positive T r U b k) T.Ω :=
    (t r U b k hk).imp_left (read_iff (denominator h r U b k).symm).mp
  apply ((controlled_positive h p V z f).mul (controlled_positive h q W w g)).test h
  exact Inverse.dense h M.J M.trans (denominator h p V z f) (denominator h q W w g)
    (commute h M p q V W z w hf hg sp)
    (cost p V z f hf) (cost q W w g hg)
    (IsCompact.union hf hg)
    (outside h M p V z hf subset_union_left) (outside h M q W w hg subset_union_right)
    (LocalCore.total_of_sym h)

include h M in
theorem graph_of_tests (t : ScalarTests T) : GraphPair.Pairs M.Z.fields :=
  pairs h M (moments_of_tests h M t)

end SectorGap.WordRange

#print axioms SectorGap.Inverse.distant
#print axioms SectorGap.Inverse.dense
#print axioms SectorGap.WordRange.Vacuum.tests
#print axioms SectorGap.WordRange.moments_of_tests
#print axioms SectorGap.WordRange.graph_of_tests
