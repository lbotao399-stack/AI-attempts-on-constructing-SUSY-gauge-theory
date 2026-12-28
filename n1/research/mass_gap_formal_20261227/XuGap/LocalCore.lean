import XuGap.LocalPolynomial

/-!
# Graded exchange after simultaneous limits on a common input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O W : Set Momentum} {p q : Bool}

variable {A B : CoreField R.smooth} {x : R.smooth} {u v w z : H}

def LocalCorePair (F : ContinuumFields R ι) (O : Set Momentum) (p : Bool)
    (A : CoreField R.smooth) : Prop :=
  LocalPolynomial F O p A.act ∧ LocalPolynomial F O p A.back

theorem LocalCorePair.product (h : LocalCorePair F O p A) (k : LocalCorePair F O q B) :
    LocalCorePair F O (p ^^ q) (A.product B) := by
  refine ⟨h.1.product k.1,?_⟩
  rw [Bool.xor_comm]
  exact k.2.product h.2

theorem LocalCorePair.basic (i : ι) {f g : SpaceTest}
    (hf : HasCompactSupport ⇑f) (hs : tsupport f ⊆ O)
    (hg : HasCompactSupport ⇑g) (ht : tsupport g ⊆ O)
    (he : ∀ a, conj (f a) = g a) :
    LocalCorePair F O (F.parity i) (F.smear i f) := by
  have hback : (F.smear i f).back = (F.smear (F.conjugate i) g).act := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply R.dense.eq_zero_of_inner_right (𝕜 := ℂ)
    intro v
    change ⟪(v:H), ((F.smear i f).back u : H)-((F.smear (F.conjugate i) g).act u : H)⟫_ℂ = _
    rw [inner_sub_right,sub_eq_zero,← (F.smear i f).formal,← inner_conj_symm,
      F.sample i f hf,F.sample _ g hg,← integral_conj]
    apply integral_congr_ae
    filter_upwards with a
    rw [map_mul,he,F.adjoint]
    rfl
  refine ⟨.basic i f hf hs,?_⟩
  rw [hback,← F.same i]
  exact .basic _ _ hg ht

theorem LocalCorePair.anti (h : LocalCorePair F O true A) (k : LocalCorePair F W true B)
    (hs : apart O W) (x : R.smooth) :
    ⟪(A.act x : H),(B.act x : H)⟫_ℂ + ⟪(B.back x : H),(A.back x : H)⟫_ℂ = 0 := by
  have he : A.back * B.act = -(B.act * A.back) := h.2.spacelike k.1 hs
  have hy : A.back (B.act x) = -(B.act (A.back x)) :=
    DFunLike.congr_fun he x
  rw [A.formal,hy,Submodule.coe_neg,inner_neg_right]
  change -_ + ⟪(B.reverse.act x : H),(A.back x : H)⟫_ℂ = _
  rw [B.reverse.formal]
  exact neg_add_cancel _

/-- A vector and its adjoint reading are approximated by the same polynomials. -/
def LocalVector (F : ContinuumFields R ι) (O : Set Momentum) (p : Bool)
    (x : R.smooth) (u v : H) : Prop :=
  (u,v) ∈ closure {a : H × H | ∃ A, LocalCorePair F O p A ∧
      a = ((A.act x : H),(A.back x : H))}

theorem LocalCorePair.localize (h : LocalCorePair F O p A) (x : R.smooth) :
    LocalVector F O p x (A.act x : H) (A.back x : H) :=
  subset_closure ⟨A,h,rfl⟩

theorem LocalVector.anti (h : LocalVector F O true x u v)
    (k : LocalVector F W true x w z) (hs : apart O W) :
    ⟪u,w⟫_ℂ + ⟪z,v⟫_ℂ = 0 := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨b,hb,tb⟩ := mem_closure_iff_seq_limit.mp k
  have t := (ta.fst_nhds.inner (𝕜 := ℂ) tb.fst_nhds).add (tb.snd_nhds.inner (𝕜 := ℂ) ta.snd_nhds)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  obtain ⟨A,hA,eA⟩ := ha n
  obtain ⟨B,hB,eB⟩ := hb n
  simp only [eA,eB]
  exact (hA.anti hB hs x).symm

#print axioms XuGap.LocalCorePair.product
#print axioms XuGap.LocalCorePair.basic
#print axioms XuGap.LocalCorePair.anti
#print axioms XuGap.LocalCorePair.localize
#print axioms XuGap.LocalVector.anti

end XuGap
