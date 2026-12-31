import SectorGap.Ambient
import XuGap.LocalCore
import GoT.Lib.Labels

/-!
# A single joint range condition on the field core

For a smear A write D(A) = 1 + A♯ A, using its formal adjoint.
On the range of D(A) and D(A♯) the four bounded projection entries
have polynomial formulas. For two spacelike smears the denominators
are even and commute on the core. Density of D(A)D(B) on the core,
applied also to conjugate labels and tests, suffices to lift all signs.
No spectral commutation of the unbounded smears is assumed.
-/

noncomputable section
open XuGap ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.GraphPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {p q : Bool} {O W : Set Momentum}

/-- Both columns are needed for general (not necessarily real) tests. -/
def den (A : CoreField D) : Bool → Module.End ℂ D
  | false => 1 + A.back * A.act
  | true => 1 + A.act * A.back

def num (A : CoreField D) : Index → Module.End ℂ D
  | (false,false) => 1
  | (false,true) => A.back
  | (true,false) => A.act
  | (true,true) => A.act * A.back

theorem proj_dual (A : CoreField D) (d : Dense (D : Set H)) (y : D) :
    (A.closure d).proj 1 (graphPair (-(A.back y : H)) (y : H)) = 0 := by
  let S := A.closure d
  let u := graphPair (-(A.back y : H)) (y : H)
  let v := S.proj 1 u
  have hv : S.Rel v.fst (((1:ℝ):ℂ) • v.snd) := S.proj_mem 1 u
  rw [Complex.ofReal_one,one_smul] at hv
  have hz : ⟪v,u⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪v.fst,-(A.back y : H)⟫_ℂ + ⟪v.snd,(y : H)⟫_ℂ = 0
    rw [inner_neg_right,A.closure_back d y _ _ hv,neg_add_cancel]
  have he := S.proj_energy 1 u
  rw [inner_eq_zero_symm.mp hz,Complex.zero_re] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)

theorem proj_core (A : CoreField D) (d : Dense (D : Set H)) (x : D) :
    (A.closure d).proj 1 (graphPair (x : H) (A.act x : H)) =
      graphPair (x : H) (A.act x : H) := by
  apply FieldGraph.proj_fix
  change (A.closure d).Rel (x : H) (((1:ℝ):ℂ) • (A.act x : H))
  rw [Complex.ofReal_one,one_smul]
  exact A.closure_act d x

theorem left_column (A : CoreField D) (d : Dense (D : Set H)) (x : D) :
    (A.closure d).proj 1 (graphPair (den A false x : H) 0) =
      graphPair (x : H) (A.act x : H) := by
  have he : graphPair (den A false x : H) 0 =
      graphPair (x : H) (A.act x : H) -
      graphPair (-(A.back (A.act x) : H)) (A.act x : H) := by
    apply (WithLp.equiv 2 (H × H)).injective
    apply Prod.ext
    · change (x : H) + (A.back (A.act x) : H) = (x : H) - -(A.back (A.act x) : H)
      rw [sub_neg_eq_add]
    · exact (sub_self (A.act x : H)).symm
  rw [he,map_sub,proj_core,proj_dual,sub_zero]

theorem right_column (A : CoreField D) (d : Dense (D : Set H)) (y : D) :
    (A.closure d).proj 1 (graphPair 0 (den A true y : H)) =
      graphPair (A.back y : H) (A.act (A.back y) : H) := by
  have he : graphPair 0 (den A true y : H) =
      graphPair (A.back y : H) (A.act (A.back y) : H) +
      graphPair (-(A.back y : H)) (y : H) := by
    apply (WithLp.equiv 2 (H × H)).injective
    apply Prod.ext
    · exact (add_neg_cancel (A.back y : H)).symm
    · exact add_comm (y : H) (A.act (A.back y) : H)
  rw [he,map_add,proj_core,proj_dual,add_zero]

theorem entry_den (A : CoreField D) (d : Dense (D : Set H)) (a : Index) (x : D) :
    entry (A.closure d) a (den A a.2 x : H) = (num A a x : H) := by
  rcases a with ⟨_|_,_|_⟩
  · exact congrArg (fun v : GraphSpace H => v.fst) (left_column A d x)
  · exact congrArg (fun v : GraphSpace H => v.fst) (right_column A d x)
  · rw [entry, approx_one]
    exact congrArg (fun v : GraphSpace H => v.snd) (left_column A d x)
  · exact congrArg (fun v : GraphSpace H => v.snd) (right_column A d x)

variable {A B : CoreField R.smooth}

theorem den_local (h : LocalCorePair F O p A) (b : Bool) :
    LocalPolynomial F O false (den A b) := by
  have e : (p ^^ p) = false := by cases p <;> rfl
  cases b
  · exact .add .unit (e ▸ h.2.product h.1)
  · exact .add .unit (e ▸ h.1.product h.2)

theorem num_local (h : LocalCorePair F O p A) (a : Index) :
    LocalPolynomial F O (degree p a) (num A a) := by
  rcases a with ⟨_|_,_|_⟩
  · exact .unit
  · exact h.2
  · exact h.1
  · have e : (p ^^ p) = false := by cases p <;> rfl
    change LocalPolynomial F O false (A.act * A.back)
    exact e ▸ h.1.product h.2

theorem through_right (ha : LocalCorePair F O p A) (hb : LocalCorePair F W q B)
    (h : apart O W) (a b : Index) (v : R.smooth) :
    entry (A.closure R.dense) a
      (entry (B.closure R.dense) b ((den A a.2 * den B b.2) v : H)) =
      ((num A a * num B b) v : H) := by
  have dd : den A a.2 * den B b.2 = den B b.2 * den A a.2 :=
    (den_local ha a.2).spacelike (den_local hb b.2) h
  have dn : den A a.2 * num B b = num B b * den A a.2 :=
    (den_local ha a.2).spacelike (num_local hb b) h
  have e := DFunLike.congr_fun dn v
  simp only [Module.End.mul_apply] at e
  rw [dd,Module.End.mul_apply,entry_den,← e,entry_den,Module.End.mul_apply]

theorem apart_reverse (h : apart O W) : apart W O := by
  intro y hy x hx
  rw [norm_sub_rev,sub_sq_comm]
  exact h x hx y hy

theorem graded_of_dense (ha : LocalCorePair F O p A) (hb : LocalCorePair F W q B)
    (h : apart O W) (a b : Index)
    (d : DenseRange fun v : R.smooth => ((den A a.2 * den B b.2) v : H)) :
    graded (degree p a) (degree q b)
      (entry (A.closure R.dense) a) (entry (B.closure R.dense) b) := by
  let X := entry (A.closure R.dense) a
  let Y := entry (B.closure R.dense) b
  let Z := if degree p a && degree q b then -(Y * X) else Y * X
  have e : ⇑(X * Y) = ⇑Z := by
    apply d.equalizer (X * Y).continuous Z.continuous
    funext v
    have dd : den A a.2 * den B b.2 = den B b.2 * den A a.2 :=
      (den_local ha a.2).spacelike (den_local hb b.2) h
    have e₁ : (X * Y) ((den A a.2 * den B b.2) v : H) =
        ((num A a * num B b) v : H) := through_right ha hb h a b v
    have e₂ : (Y * X) ((den A a.2 * den B b.2) v : H) =
        ((num B b * num A a) v : H) := by
      rw [dd]
      exact through_right hb ha (apart_reverse h) b a v
    have e₃ := (num_local ha a).spacelike (num_local hb b) h
    unfold fieldExchange at e₃
    simp only [Function.comp_apply,Z,e₁,e₃]
    split <;> simp only [ContinuousLinearMap.neg_apply,LinearMap.neg_apply,Submodule.coe_neg,e₂]
  exact DFunLike.coe_injective e

theorem support_cj (f : SpaceTest) : tsupport (GoT.cj f) = tsupport f := by
  apply congrArg (fun s : Set Momentum => closure s)
  apply Set.ext
  intro x
  change conj (f x) ≠ 0 ↔ f x ≠ 0
  simp

theorem compact_cj {f : SpaceTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(GoT.cj f) := by
  change IsCompact (tsupport (GoT.cj f))
  rwa [support_cj]

/-- Use the same compact adjoint test as in XuGap.LocalCorePair.basic. -/
theorem back_cj (F : ContinuumFields R ι) (i : ι) {f : SpaceTest}
    (hf : HasCompactSupport ⇑f) :
    (F.smear i f).back = (F.smear (F.conjugate i) (GoT.cj f)).act := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply R.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro v
  rw [inner_sub_right,sub_eq_zero,← (F.smear i f).formal,← inner_conj_symm,
    F.sample i f hf,F.sample _ _ (compact_cj hf),← integral_conj]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_mul,GoT.cj_apply,F.adjoint]
  rfl

theorem local_smear (F : ContinuumFields R ι) (i : ι) {f : SpaceTest}
    (hf : HasCompactSupport ⇑f) :
    LocalCorePair F (tsupport f) (F.parity i) (F.smear i f) :=
  .basic _ hf Subset.rfl (compact_cj hf) (support_cj f).subset fun _ => rfl

theorem as_left (F : ContinuumFields R ι) (i : ι) {f : SpaceTest}
    (hf : HasCompactSupport ⇑f) (s : Bool) :
    ∃ k : ι, ∃ u : SpaceTest, HasCompactSupport ⇑u ∧ tsupport u = tsupport f ∧
      den (F.smear i f) s = den (F.smear k u) false := by
  cases s
  · exact ⟨i,f,hf,rfl,rfl⟩
  · refine ⟨F.conjugate i,GoT.cj f,compact_cj hf,support_cj f,?_⟩
    rw [den,den,back_cj F i hf,back_cj F _ (compact_cj hf),F.involutive,GoT.cj_cj]

/-- One positive denominator product per ordered spacelike pair.
Completeness of the common core in its own norm is not required. -/
def JointRange (F : ContinuumFields R ι) : Prop :=
  ∀ (i j : ι) (f g : SpaceTest), HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    apart (tsupport f) (tsupport g) →
    DenseRange fun v : R.smooth =>
      ((den (F.smear i f) false * den (F.smear j g) false) v : H)

theorem pairs_of_joint (d : JointRange F) : Pairs F := by
  intro i j f g hf hg h a b
  apply graded_of_dense (local_smear F i hf) (local_smear F j hg) h
  obtain ⟨k,u,hu,s,e⟩ := as_left F i hf a.2
  obtain ⟨l,v,hv,t,w⟩ := as_left F j hg b.2
  rw [e,w]
  exact d k l u v hu hv (by rwa [s,t])

def net_of_joint (d : JointRange F) : AmbientNet F :=
  ambient (pairs_of_joint d)

end SectorGap.GraphPair

#print axioms SectorGap.GraphPair.entry_den
#print axioms SectorGap.GraphPair.graded_of_dense
#print axioms SectorGap.GraphPair.pairs_of_joint
#print axioms SectorGap.GraphPair.net_of_joint
