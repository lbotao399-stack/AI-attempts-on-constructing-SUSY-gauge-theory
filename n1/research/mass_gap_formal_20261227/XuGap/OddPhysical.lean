import XuGap.OddLocalPair

/-!
# Locality of the translated time columns on all bounded-energy inputs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι) (e : GapScale) {r : ℝ}
    (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (i : ι)

def oddPlace (e : GapScale) (x : Spatial) := (e:ℝ)⁻¹ • spaceVector x

theorem oddPlace_cont (e : GapScale) : Continuous (oddPlace e) :=
  continuous_const.smul spaceVector.continuous

theorem odd_test (u : ShortSeed 1) (x : Spatial) (n : ℕ) :
    ∃ f : SpaceTest, HasCompactSupport ⇑f ∧ (∀ z, conj (f z) = f z) ∧
      tsupport f ⊆ Metric.closedBall (oddPlace e x) (4*(e:ℝ)⁻¹) ∧
      ∀ z, f (z+oddPlace e x) = scaledTest e (spaceBump n) u.f u.support 0 z := by
  let g := scaledTest e (spaceBump n) u.f u.support 0
  obtain ⟨f,hf,hs,hh⟩ := translated_test (oddPlace e x) g (scaledTest_compact _ _ _ _ _)
  refine ⟨f,hf,?_,?_,hh⟩
  · intro z
    have he := hh (z - oddPlace e x)
    rw [sub_add_cancel] at he
    rw [he]
    exact u.profile_real _ _ _ _
  intro z hz
  have h : z - oddPlace e x ∈ tsupport g := hs hz
  have k : tsupport g ⊆ localCone (4 / (e:ℝ)) :=
    scaledTest_support e (η := 4) (by norm_num) (by simpa using spaceBump_bound n)
      (by simpa using u.support) (by norm_num)
  rw [Metric.mem_closedBall,dist_eq_norm,← div_eq_mul_inv]
  exact (split_norm _).trans (k h)

def ContinuumSector.oddAt (f : TimeTest) (x : Spatial) :=
  S.transport (oddPlace e x) (X.oddColumn e i f)

theorem ContinuumSector.oddAt_cont (f : TimeTest) (v : H) :
    Continuous fun x => X.oddAt e i f x v :=
  (S.transport_cont _ v).comp (oddPlace_cont e)

theorem ContinuumSector.oddAt_limit (u : ShortSeed 1) (x : Spatial) (v : H) :
    Tendsto (fun n => S.move (oddPlace e x)
      ((X.fields.smear i (scaledTest e (spaceBump n) u.f u.support 0)).act
        (S.lowInput e (S.move (-(oddPlace e x)) v)))) atTop (𝓝 (X.oddAt e i u.f x v)) :=
  (S.move (oddPlace e x)).continuous.continuousAt.tendsto.comp (X.odd_limit e u i _)

theorem ContinuumSector.odd_far (u : ShortSeed 1) {i j : ι}
    (hi : X.fields.parity i = true) (hj : X.fields.parity j = true)
    (x y : Spatial) (hxy : 24 < ‖y-x‖) (v : H) :
    ⟪X.oddAt e i u.f x v,X.oddAt e j u.f y v⟫_ℂ +
    ⟪X.oddAt e (X.fields.conjugate j) u.f y v,X.oddAt e (X.fields.conjugate i) u.f x v⟫_ℂ = 0 := by
  have h := ((X.oddAt_limit e i u x v).inner (𝕜 := ℂ) (X.oddAt_limit e j u y v)).add
    ((X.oddAt_limit e (X.fields.conjugate j) u y v).inner (𝕜 := ℂ)
      (X.oddAt_limit e (X.fields.conjugate i) u x v))
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with n
  obtain ⟨f,hf,rf,sf,ef⟩ := odd_test e u x n
  obtain ⟨g,hg,rg,sg,eg⟩ := odd_test e u y n
  have ht := apart_translates (inv_pos.mpr e.property.1) 0 hxy
  simp only [zero_add] at ht
  have ha := X.odd_pair hi hj hf hg rf rg (apart_mono ht sf sg) (S.lowInput e v)
  have hc := scaledTest_compact e (spaceBump n) u.f u.support 0
  rw [X.odd_translate e i hc hf ef,X.odd_translate e j hc hg eg,
    X.odd_translate e _ hc hg eg,X.odd_translate e _ hc hf ef] at ha
  exact ha.symm

def ContinuumSector.oddBand (u : ShortSeed 1) {i : ι} (hi : X.fields.parity i = true) :
    OddBand H 24 ‖X.oddColumn e i u.f‖ ‖X.oddColumn e (X.fields.conjugate i) u.f‖ where
  A := X.oddAt e i u.f
  B := X.oddAt e (X.fields.conjugate i) u.f
  contA := X.oddAt_cont e i u.f
  contB := X.oddAt_cont e _ u.f
  boundA x := S.transport_bound (oddPlace e x) _
  boundB x := S.transport_bound (oddPlace e x) _
  locality := X.odd_far e u hi hi

#print axioms XuGap.oddPlace_cont
#print axioms XuGap.odd_test
#print axioms XuGap.ContinuumSector.oddAt_cont
#print axioms XuGap.ContinuumSector.oddAt_limit
#print axioms XuGap.ContinuumSector.odd_far

end XuGap
