import SectorGap.GraphRange
import SectorGap.WordRange
import SectorGap.Pure

/-!
# From compact vacuum moments to the whole-space ambient net

The identification of the positive products is proved on each vector.
It survives quotienting the names by fields which act as zero.
-/

noncomputable section
open GoT GoT.Ward XuGap Set
open GoT.WardLib.ModelCharges GoT.WardLib.ModelPinned
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.WordRange
open Pure GraphPair

variable {T : Theory} (h : SYM T) (M : Model T)

def smeared (p : Bool) (V : T.L) (z : ℂ) (f : Test) :=
  M.Z.fields.smear (p,lab T V z) f

theorem act_eq (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) (v : T.U.smooth) :
    (smeared M p V z f).act (raise M v) = raise M (act T p V z f v) := by
  apply Subtype.ext
  change ((M.Z.fields.smear (p,lab T V z) f).act _ : T.H) = (act T p V z f v : T.H)
  rw [smear_pinned M p V z f hf _ v rfl,ext_apply]
  rfl

include h in
theorem back_eq (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) (v : T.U.smooth) :
    (smeared M p V z f).back (raise M v) = raise M (back T p V z f v) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply M.J.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro x
  rw [inner_sub_left,sub_eq_zero,← inner_conj_symm,← (smeared M p V z f).formal,
    inner_conj_symm]
  change ⟪(raise M v : T.H), ((smeared M p V z f).act (raise M (low M x)) : T.H)⟫_ℂ =
    ⟪(raise M (back T p V z f v) : T.H), (x : T.H)⟫_ℂ
  rw [act_eq M p V z hf]
  exact formal h p V z f (low M x) v

include h in
theorem positive_eq (p : Bool) (V : T.L) (z : ℂ) {f : Test}
    (hf : HasCompactSupport ⇑f) (v : T.U.smooth) :
    den (smeared M p V z f) false (raise M v) = raise M (positive T p V z f v) := by
  rw [den,LinearMap.add_apply,Module.End.mul_apply,act_eq M p V z hf,back_eq h M p V z hf]
  rfl

include h in
theorem range_eq (p q : Bool) (V W : T.L) (z w : ℂ) {f g : Test}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    range (fun v : M.J.resolution.smooth =>
      ((den (smeared M p V z f) false * den (smeared M q W w g) false) v : T.H)) =
    range (fun v : T.U.smooth =>
      ((positive T p V z f * positive T q W w g) v : T.H)) := by
  have e (v : T.U.smooth) :
      ((den (smeared M p V z f) false * den (smeared M q W w g) false) (raise M v) : T.H) =
      ((positive T p V z f * positive T q W w g) v : T.H) := by
    rw [Module.End.mul_apply,positive_eq h M q W w hg,positive_eq h M p V z hf]
    rfl
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨low M v,(e (low M v)).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨raise M v,e v⟩

include h in
theorem moments_iff : Moments T ↔ JointRange M.Z.fields := by
  constructor
  · rintro a ⟨p,i⟩ ⟨q,j⟩ f g hf hg r
    obtain ⟨⟨V,z⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ i
    obtain ⟨⟨W,w⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ j
    unfold DenseRange
    change Dense (range (fun v : M.J.resolution.smooth =>
      ((den (smeared M p V z f) false * den (smeared M q W w g) false) v : T.H)))
    rw [range_eq h M p q V W z w hf hg]
    exact (a p q V W z w f g hf hg r).dense h
  intro d p q V W z w f g hf hg r
  have c := (controlled_positive h p V z f).mul (controlled_positive h q W w g)
  apply c.test h
  unfold DenseRange
  rw [← range_eq h M p q V W z w hf hg]
  exact d (p,lab T V z) (q,lab T W w) f g hf hg r

include h in
theorem pairs (a : Moments T) : Pairs M.Z.fields :=
  pairs_of_joint ((moments_iff h M).mp a)

include h in
theorem pure_net (a : Moments T) :
    ∃ N : AmbientNet M.Z.fields, N.alg univ = ⊤ :=
  ⟨ambient (pairs h M a),Pure.whole h M _⟩

end SectorGap.WordRange

#print axioms SectorGap.WordRange.range_eq
#print axioms SectorGap.WordRange.moments_iff
#print axioms SectorGap.WordRange.pairs
#print axioms SectorGap.WordRange.pure_net
