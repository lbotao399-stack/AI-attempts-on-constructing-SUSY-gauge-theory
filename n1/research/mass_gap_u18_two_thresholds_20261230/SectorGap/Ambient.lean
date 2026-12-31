import SectorGap.GraphPair

/-!
# Constructing the ambient algebra

The observation algebra of each region is the commutant of its graph
commutant. To pass from single graph entries to arbitrary homogeneous
operators, twist one odd factor by the physical grading, take the
commutant, and repeat with the roles interchanged.
-/

noncomputable section
open XuGap ContinuousLinearMap Set

namespace SectorGap.GraphPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {X Y U : H →L[ℂ] H} {p q : Bool}
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O V : Set Momentum}

def twist (g : Grading D) (p : Bool) (X : H →L[ℂ] H) := if p then g.sign * X else X

theorem twist_iff {g : Grading D} (hy : g.matches Y q) :
    graded p q X Y ↔ Commute (twist g p X) Y := by
  cases p
  · rfl
  change X * Y = (if true && q then -(Y * X) else Y * X) ↔
    g.sign * X * Y = Y * (g.sign * X)
  have inj : Function.Injective (fun Z : H →L[ℂ] H => g.sign * Z) := by
    intro A B h
    have t := congrArg (fun W => g.sign * W) h
    change g.sign * (g.sign * A) = g.sign * (g.sign * B) at t
    rwa [← mul_assoc,← mul_assoc,g.sign_square,one_mul,one_mul] at t
  rw [mul_assoc,← mul_assoc Y,hy,mul_assoc]
  cases q
  · exact inj.eq_iff.symm
  · change X * Y = -(Y * X) ↔ g.sign * (X * Y) = -g.sign * (Y * X)
    rw [neg_mul, ← mul_neg g.sign (Y * X)]
    exact inj.eq_iff.symm

theorem lift_right (k : ∀ (i : ι) (f : SpaceTest), HasCompactSupport ⇑f → tsupport f ⊆ O →
    ∀ a : Index, graded p (degree (F.parity i) a) X
      (entry ((F.smear i f).closure R.dense) a))
    (obs : Y ∈ F.observations O) (hy : F.grade.matches Y q) : graded p q X Y := by
  apply (twist_iff hy).mpr
  have e : GraphComm R.dense (F.fields O) (twist F.grade p X) := by
    apply commute_iff.mpr
    rintro _ ⟨i,f,hf,hs,rfl⟩ a
    exact (twist_iff (homogeneous R.dense (F.odd_even i f) a)).mp (k i f hf hs a)
  exact (show Commute Y (twist F.grade p X) from ContinuousLinearMap.ext (obs _ e)).symm

theorem region (k : Pairs F) (h : apart O V)
    (a : X ∈ F.observations O) (b : Y ∈ F.observations V)
    (hx : F.grade.matches X p) (hy : F.grade.matches Y q) : graded p q X Y := by
  apply lift_right _ b hy
  intro j g hg s c
  apply graded.symm
  apply lift_right _ a hx
  intro i f hf r d
  exact (k i j f g hf hg (apart_mono h r s) d c).symm

theorem conjugate (g : Grading D) (h : Commute X Y) :
    Commute (g.sign * X * g.sign) (g.sign * Y * g.sign) := by
  have m (A B : H →L[ℂ] H) :
      g.sign * A * g.sign * (g.sign * B * g.sign) = g.sign * (A * B) * g.sign := by
    rw [← mul_assoc,← mul_assoc, mul_assoc (g.sign * A), g.sign_square, mul_one, mul_assoc g.sign A B]
  exact (m X Y).trans (by rw [h.eq, m Y X])

theorem grade_comm {g : Grading D} (h : Commute U X) (hx : g.matches X p) :
    Commute (g.sign * U * g.sign) X := by
  have e := (conjugate g h).eq
  rw [mul_assoc g.sign X, hx] at e
  cases p <;> simpa only [Grading.output,if_true,Bool.false_eq_true,if_false,
    neg_mul,mul_neg,← mul_assoc g.sign g.sign,g.sign_square,one_mul,neg_inj] using e

theorem observed_grade (a : X ∈ F.observations O) :
    F.grade.sign * X * F.grade.sign ∈ F.observations O := by
  intro U u
  have b : GraphComm R.dense (F.fields O) (F.grade.sign * U * F.grade.sign) := by
    apply commute_iff.mpr
    rintro _ ⟨i,f,hf,hs,rfl⟩ j
    exact grade_comm (commute_iff.mp u _ ⟨i,f,hf,hs,rfl⟩ j)
      (homogeneous R.dense (F.odd_even i f) j)
  have e := conjugate F.grade
    (show Commute X (F.grade.sign * U * F.grade.sign) from ContinuousLinearMap.ext (a _ b))
  have z : F.grade.sign * (F.grade.sign * U * F.grade.sign) * F.grade.sign = U := by
    rw [← mul_assoc,← mul_assoc,F.grade.sign_square,one_mul,mul_assoc,F.grade.sign_square,mul_one]
  rw [z] at e
  intro v
  exact congrArg (fun W : H →L[ℂ] H => W v) e.eq

def algebra (F : ContinuumFields R ι) (O : Set Momentum) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := F.observations O
  add_mem' := by
    intro A B a b U u x
    change A (U x) + B (U x) = U (A x + B x)
    rw [map_add,a _ u,b _ u]
  mul_mem' := fun a b => Observed.mul a b
  algebraMap_mem' c U _ x :=
    congrArg (fun W : H →L[ℂ] H => W x) (Algebra.commutes c U)
  star_mem' := by
    intro A a
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact Observed.adjoint_closed a

def ambient (h : Pairs F) : AmbientNet F where
  alg := algebra F
  mono _ _ _ _ s := fun _ e => F.isotony s e
  closed := by
    intro O _ X h U a x
    have c : commutesWithSet (algebra F O) U := by
      intro Y hy
      exact (show Commute Y U from ContinuousLinearMap.ext (hy U a)).symm
    exact congrArg (fun W : H →L[ℂ] H => W x) (h U c).eq
  graded _ _ _ a := observed_grade a
  localPair _ _ _ _ hv _ a _ b _ _ hx hy := region h hv a b hx hy
  affiliated := by
    intro i f hf O _ s U k
    have a : GraphComm R.dense (F.fields O) U := graphComm_of_observed k
    exact (a _ ⟨i,f,hf,s,rfl⟩).1

theorem ambient_iff : Nonempty (AmbientNet F) ↔ Pairs F :=
  ⟨fun ⟨N⟩ => necessary N, fun a => ⟨ambient a⟩⟩

end SectorGap.GraphPair

#print axioms SectorGap.GraphPair.region
#print axioms SectorGap.GraphPair.ambient_iff
