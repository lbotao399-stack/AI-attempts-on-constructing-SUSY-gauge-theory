import SectorGap.FieldPowers
import SectorGap.VacDense
import SectorGap.DyadLog

/-!
# A sparse alternating word bound at the vacuum alone

The spacelike test separating the two original smears has a different
role from the translation used to move the spectator word away from
their union. Both apply to the same graph denominators.
-/

noncomputable section
namespace SectorGap.WordRange
open GoT GoT.Ward GoT.WardLib.ModelPoint XuGap Set
open GraphPair Pure Defect Exterior
open scoped InnerProductSpace

variable {T : Theory} (h : SYM T) (M : Model T)

def Vacuum (T : Theory) : Prop :=
  ∀ (p : Bool) (V : T.L) (z : ℂ) (f : Test), HasCompactSupport ⇑f →
    Defect.Read (positive T p V z f) T.Ω

include h in
theorem denominator (p : Bool) (V : T.L) (z : ℂ) (f : Test) :
    Denominator (positive T p V z f) := by
  have sym (x y : T.U.smooth) : ⟪positive T p V z f x,y⟫_ℂ = ⟪x,positive T p V z f y⟫_ℂ := by
    rw [form h]
    conv_rhs => rw [← inner_conj_symm,form h]
    rw [map_add,inner_conj_symm,inner_conj_symm]
  refine ⟨sym,fun x => ?_⟩
  rw [← sym,form h,Complex.add_re,self_re,self_re]
  exact le_add_of_nonneg_right (sq_nonneg _)

include h in
/-- The all-orders factorial estimate only has to be supplied at the vacuum. -/
theorem factorial_vacuum (g : ∀ (p : Bool) (V : T.L) (z : ℂ) (f : Test), HasCompactSupport ⇑f →
    Defect.Alternating (back T p V z f * act T p V z f) T.Ω) : Vacuum T := by
  intro p V z f hf
  apply (read_iff (denominator h p V z f).symm).mpr
  apply Growth.sparse
  refine shifted ?_ (g p V z f hf)
  intro x y
  have eq := (denominator h p V z f).symm x y
  simp only [positive,LinearMap.add_apply,Module.End.one_apply,inner_add_left,
    inner_add_right,add_right_inj] at eq
  exact eq

include h in
theorem Alternating.vacuum (b : WordRange.Alternating T) : Vacuum T := by
  apply factorial_vacuum h
  intro p V z f hf
  apply b p V z f hf
  exact Submodule.subset_span ⟨[],by simp,by simp⟩

include h in
theorem at_vacuum (t : Vacuum T) (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) : Sparse (positive T p V z f) T.Ω :=
  (read_iff (denominator h p V z f).symm).mp (t p V z f hf)

include h M in
theorem exchange (p q : Bool) (V W : T.L) (z : ℂ) {f g : Test}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (sp : apart (tsupport f) (tsupport g)) :
    Commute (positive T p V z f) (act T q W 0 g) := by
  let X := den (smeared M p V z f) false
  let Y := (smeared M q W 0 g).act
  have eq : X*Y = Y*X :=
    (den_local (local_smear M.Z.fields (p,lab T V z) hf) false).spacelike
      (local_smear M.Z.fields (q,lab T W 0) hg).1 sp
  change _ * _ = _ * _
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun eq (raise M v)
  unfold X Y at e
  simp only [Module.End.mul_apply,positive_eq h M p V z hf,act_eq M q W 0 hg] at e
  exact Subtype.ext (congrArg (fun u : M.J.resolution.smooth => (u:T.H)) e)

include h M in
theorem outside (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) {K : Set Momentum} (sub : tsupport f ⊆ K) :
    Outside (T := T) K (positive T p V z f) := by
  intro W g hg away
  have sp : apart (tsupport f) (tsupport g) :=
    apart_reverse (fun y hy x hx => away y hy x (sub hx))
  have each (q : Bool) := exchange h M p q V W z hf hg sp
  have join : T.field W g = act T false W 0 g + act T true W 0 g := by
    simp only [act,ite_self,zero_mul,zero_smul,add_zero,← LinearMap.add_apply,← map_add,part_add]
  rw [join]
  exact (each false).add_right (each true)

include h M in
theorem moments_of_vacuum (v : Vacuum T) : Moments T := by
  intro p q V W z w f g hf hg sp
  apply ((controlled_positive h p V z f).mul (controlled_positive h q W w g)).test h
  exact Exterior.dense h M.J M.trans (denominator h p V z f) (denominator h q W w g)
    (commute h M p q V W z w hf hg sp)
    (at_vacuum h v p V z hf) (at_vacuum h v q W w hg)
    (IsCompact.union hf hg)
    (outside h M p V z hf subset_union_left) (outside h M q W w hg subset_union_right)
    (LocalCore.total_of_sym h)

#print axioms SectorGap.WordRange.factorial_vacuum
#print axioms SectorGap.WordRange.Alternating.vacuum
#print axioms SectorGap.WordRange.denominator
#print axioms SectorGap.WordRange.at_vacuum
#print axioms SectorGap.WordRange.exchange
#print axioms SectorGap.WordRange.outside
#print axioms SectorGap.WordRange.moments_of_vacuum
end SectorGap.WordRange
