import XuGap.AmbientCausality

/-!
# Testing a graded ambient net on single-field graph projections

All four entries of the orthogonal projection onto a closed field
graph are contractions. Pairwise graded commutation of these entries
for compact spacelike smears is sufficient and necessary. Weak locality
on the common unbounded core alone is not used for this step.
-/

noncomputable section
open scoped InnerProductSpace
open XuGap ContinuousLinearMap Set

namespace SectorGap.GraphPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {d : Dense (D : Set H)} {M : Set (CoreField D)}
    {X Y U : H →L[ℂ] H} {p q : Bool}
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}

abbrev Index := Bool × Bool

def degree (p : Bool) : Index → Bool
  | (false,false) | (true,true) => false
  | (false,true) | (true,false) => p

def entry (S : FieldGraph H) : Index → H →L[ℂ] H
  | (false,false) => S.blockIn
  | (false,true) => S.blockOut
  | (true,false) => S.approx 1
  | (true,true) => S.effect 1

theorem approx_one (S : FieldGraph H) (x : H) :
    S.approx 1 x = (S.proj 1 (graphPair x 0)).snd := by
  rw [S.approx_apply, Complex.ofReal_one, one_smul]

theorem contraction (S : FieldGraph H) (a : Index) : ‖entry S a‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have l := (S.proj_norm 1 _).trans_eq (graphPair_left x)
  have r := (S.proj_norm 1 _).trans_eq (graphPair_right x)
  rcases a with ⟨_|_,_|_⟩
  · exact (WithLp.norm_fst_le H _).trans l
  · exact (WithLp.norm_fst_le H _).trans r
  · rw [entry,approx_one]
    exact (WithLp.norm_snd_le H _).trans l
  · exact (WithLp.norm_snd_le H _).trans r

theorem star_entry (S : FieldGraph H) (a : Index) : star (entry S a) = entry S a.swap := by
  have off : adjoint (S.approx 1) = S.blockOut := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [adjoint_inner_right,approx_one]
    have e := S.proj_symm 1 (graphPair x 0) (graphPair 0 y)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at e
    change ⟪_,(0 : H)⟫_ℂ + ⟪(S.proj 1 (graphPair x 0)).snd,y⟫_ℂ =
      ⟪x,S.blockOut y⟫_ℂ + ⟪(0 : H),_⟫_ℂ at e
    simpa only [inner_zero_left,inner_zero_right,add_zero,zero_add] using e
  rw [ContinuousLinearMap.star_eq_adjoint]
  rcases a with ⟨_|_,_|_⟩
  · change adjoint S.blockIn = S.blockIn
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [adjoint_inner_right]
    have e := S.proj_symm 1 (graphPair x 0) (graphPair y 0)
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply] at e
    change ⟪S.blockIn x,y⟫_ℂ + ⟪_,(0 : H)⟫_ℂ =
      ⟪x,S.blockIn y⟫_ℂ + ⟪(0 : H),_⟫_ℂ at e
    simpa only [inner_zero_left,inner_zero_right,add_zero] using e
  · change adjoint S.blockOut = S.approx 1
    rw [← off,adjoint_adjoint]
  · exact off
  · change adjoint (S.effect 1) = S.effect 1
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [adjoint_inner_right,S.effect_symm]

theorem homogeneous {A : CoreField D} {g : Grading D} (dense : Dense (D : Set H))
    (h : A.Homogeneous g p) (a : Index) :
    g.matches (entry (A.closure dense) a) (degree p a) := by
  let S := A.closure dense
  have st : S.Stable g.sign (g.output p) := CoreField.grade_closed dense h
  have ad : S.Stable (adjoint g.sign) (adjoint (g.output p)) := by
    rwa [g.hermitian,g.output_self]
  rcases a with ⟨_|_,_|_⟩
  · change S.blockIn * g.sign = g.sign * S.blockIn
    apply ContinuousLinearMap.ext
    intro x
    have e := congrArg (fun z : GraphSpace H => z.fst)
      (S.intertwine 1 st ad (graphPair x 0))
    change (S.proj 1 (graphPair (g.sign x) (g.output p 0))).fst = g.sign (S.blockIn x) at e
    rw [map_zero] at e
    exact e
  · change S.blockOut * g.sign = g.output p * S.blockOut
    apply ContinuousLinearMap.ext
    intro x
    have e := congrArg (fun z : GraphSpace H => z.fst)
      (S.intertwine 1 st ad (graphPair 0 x))
    change (S.proj 1 (graphPair (g.sign 0) (g.output p x))).fst = g.sign (S.blockOut x) at e
    rw [map_zero] at e
    change S.blockOut (g.output p x) = g.sign (S.blockOut x) at e
    change S.blockOut (g.sign x) = g.output p (S.blockOut x)
    cases p <;> simp [Grading.output] at e ⊢
    · exact e
    · exact neg_eq_iff_eq_neg.mp e
  · change S.approx 1 * g.sign = g.output p * S.approx 1
    exact ContinuousLinearMap.ext fun x => (S.local_blocks 1 st ad x).2
  · change S.effect 1 * g.sign = g.sign * S.effect 1
    apply ContinuousLinearMap.ext
    intro x
    have e := (S.local_blocks 1 st ad x).1
    change S.effect 1 (g.sign x) = g.sign (S.effect 1 x)
    cases p <;> simpa [Grading.output] using e

theorem observed {A : CoreField D} (hd : Dense (D : Set H)) (h : A ∈ M) (a : Index) :
    Observed hd M (entry (A.closure hd) a) := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := CoreField.observed_rows hd h
  rcases a with ⟨_|_,_|_⟩
  · exact a₁
  · exact a₂
  · exact a₃
  · exact a₄

theorem commute_iff :
    GraphComm d M U ↔ ∀ A ∈ M, ∀ a : Index, Commute U (entry (A.closure d) a) := by
  constructor
  · intro g A h a
    exact (show Commute (entry (A.closure d) a) U from
      ContinuousLinearMap.ext (observed d h a U g)).symm
  intro k A h
  have ka (a : Index) : Commute (adjoint U) (entry (A.closure d) a) := by
    have e := congrArg star (k A h a.swap).eq
    rw [star_mul,star_mul,star_entry,Prod.swap_swap,ContinuousLinearMap.star_eq_adjoint] at e
    exact e.symm
  exact ⟨(A.closure d).stable_of_rows U (k A h (false,false)) (k A h (false,true))
      (k A h (true,false)) (k A h (true,true)),
    (A.closure d).stable_of_rows _ (ka (false,false)) (ka (false,true))
      (ka (true,false)) (ka (true,true))⟩

def graded (p q : Bool) (X Y : H →L[ℂ] H) : Prop :=
  X * Y = if p && q then -(Y * X) else Y * X

theorem graded.symm (h : graded p q X Y) : graded q p Y X := by
  cases p <;> cases q <;> simp only [graded,Bool.and_true,Bool.and_false,
    Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · rw [h,neg_neg]

/-- A single compact pair requires sixteen graded equations between
bounded operators. Both diagonal entries have degree zero. -/
def Pairs (F : ContinuumFields R ι) : Prop :=
  ∀ (i j : ι) (f g : SpaceTest), HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    apart (tsupport f) (tsupport g) → ∀ a b : Index,
    graded (degree (F.parity i) a) (degree (F.parity j) b)
      (entry ((F.smear i f).closure R.dense) a) (entry ((F.smear j g).closure R.dense) b)

theorem necessary (N : AmbientNet F) : Pairs F := by
  intro i j f g hf hg h a b
  obtain ⟨O,V,o,v,s,t,h'⟩ := apart_neighborhoods hf hg h
  exact N.localPair O V o v h'
    _ (N.smeared i hf o s (observed _ (mem_singleton _) a))
    _ (N.smeared j hg v t (observed _ (mem_singleton _) b)) _ _
    (homogeneous _ (F.odd_even i f) a) (homogeneous _ (F.odd_even j g) b)

end SectorGap.GraphPair

#print axioms SectorGap.GraphPair.contraction
#print axioms SectorGap.GraphPair.homogeneous
#print axioms SectorGap.GraphPair.commute_iff
#print axioms SectorGap.GraphPair.necessary
