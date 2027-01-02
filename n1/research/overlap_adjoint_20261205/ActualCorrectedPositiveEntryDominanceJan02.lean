import ActualCorrectedHistoryEnvelopeShapeJan02
import ActualExplicitColorEntryEnvelopeMajorantJan02

/-! Pointwise positive entry domination on the true numbered
color path and typed structural map. The positive product
requires nonnegative-real entries on both price leaves;
after signed channels every complete label takes its modulus.
Native replay pending. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix
open scoped BigOperators
variable {I J K Read:Type}

def ActualEntryNonnegativeJan02 (B:ActualCountableColorPath I J Read):Prop :=
  ∀i j p c d,∃x:ℝ,0≤x ∧ B.coeff i j p c d=(x:ℂ)

def ActualEntryDominatesJan02 {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B):Prop :=
  ∀i j p c d,‖A.coeff i j p c d‖≤‖B.coeff i j (u.shape i j p) c d‖

theorem actualEntryAbsNonnegativeJan02 (B:ActualCountableColorPath I J Read):
    ActualEntryNonnegativeJan02 B.labelledEntryAbsJan02 :=
  fun i j p c d=>⟨‖B.coeff i j p c d‖,norm_nonneg _,rfl⟩

theorem actualEntryDomAbsJan02 {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u):
    ActualEntryDominatesJan02 (actualColorEnvelopeAbsIsoJan02 u):=by
  intro i j p c d
  simpa [ActualCountableColorPath.labelledEntryAbsJan02,actualColorEnvelopeAbsIsoJan02]
    using h i j p c d

theorem actualEntryDomAddJan02
    {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (h:ActualEntryDominatesJan02 u)(k:ActualEntryDominatesJan02 v):
    ActualEntryDominatesJan02 (u.add v):=by
  intro i j p c d
  rcases p with p|p
  · exact h i j p c d
  · exact k i j p c d

theorem actualEntryDomAdjJan02 {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u):
    ActualEntryDominatesJan02 u.adj:=by
  intro j i p c d
  simpa [ActualCountableColorPath.adj,ActualOldColorPathLiftIso432.adj,Matrix.conjTranspose_apply]
    using h i j p d c

theorem actualEntryDomScaleJan02 {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u)
    (c d:ℂ)(hcd:‖c‖≤‖d‖):
    ActualEntryDominatesJan02 (u.scale c d):=by
  intro i j p a b
  simp only [ActualCountableColorPath.scale,ActualOldColorPathLiftIso432.scale,
    Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul hcd (h i j p a b) (norm_nonneg _) (norm_nonneg _)

theorem actualEntryNonnegativeAddJan02 {A B:ActualCountableColorPath I J Read}
    (h:ActualEntryNonnegativeJan02 A)(k:ActualEntryNonnegativeJan02 B):
    ActualEntryNonnegativeJan02 (A.add B):=by
  intro i j p c d
  rcases p with p|p
  · exact h i j p c d
  · exact k i j p c d

theorem actualEntryNonnegativeScaleJan02 {A:ActualCountableColorPath I J Read}
    (h:ActualEntryNonnegativeJan02 A)(c:ℝ)(hc:0≤c):
    ActualEntryNonnegativeJan02 (A.scale (c:ℂ)):=by
  intro i j p a b
  obtain ⟨x,hx,he⟩:=h i j p a b
  refine ⟨c*x,mul_nonneg hc hx,?_⟩
  simp [ActualCountableColorPath.scale,Matrix.smul_apply,smul_eq_mul,he]

/-- For a positive price product, the norm of the completed color
entry is the sum of the positive terms. This step may not be used
on signed price matrices. -/
theorem actualPositiveColorProductEntryJan02
    (A B:ActualColorBlock)(hA:∀a b,∃x:ℝ,0≤x∧A a b=(x:ℂ))
    (hB:∀a b,∃x:ℝ,0≤x∧B a b=(x:ℂ))(a b:Fin 3):
    ‖(A*B) a b‖=∑c:Fin 3,‖A a c‖*‖B c b‖:=by
  classical
  have ha:∀c,A a c=(‖A a c‖:ℂ):=by
    intro c
    obtain ⟨x,hx,he⟩:=hA a c
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hb:∀c,B c b=(‖B c b‖:ℂ):=by
    intro c
    obtain ⟨x,hx,he⟩:=hB c b
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hEq:(A*B) a b=((∑c:Fin 3,‖A a c‖*‖B c b‖:ℝ):ℂ):=by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Complex.ofReal_mul,←ha c,←hb c]
  rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  positivity

theorem actualEntryDomMulJan02
    {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (h:ActualEntryDominatesJan02 u)(k:ActualEntryDominatesJan02 v)
    (hp:ActualEntryNonnegativeJan02 A')(hq:ActualEntryNonnegativeJan02 B'):
    ActualEntryDominatesJan02 (u.mul v):=by
  intro i j p c d
  rcases p with ⟨z,p,q⟩
  change ‖(A.coeff i z p*B.coeff z j q) c d‖≤
    ‖(A'.coeff i z (u.shape i z p)*B'.coeff z j (v.shape z j q)) c d‖
  rw [actualPositiveColorProductEntryJan02 _ _ (hp i z _) (hq z j _) c d]
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Finset.sum_le_sum (fun e _=>mul_le_mul (h i z p c e) (k z j q e)
    (norm_nonneg _) (norm_nonneg _))

theorem actualEntryNonnegativeMulJan02
    {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (h:ActualEntryNonnegativeJan02 A)(k:ActualEntryNonnegativeJan02 B):
    ActualEntryNonnegativeJan02 (A.mul B):=by
  intro i j p c d
  rcases p with ⟨z,p,q⟩
  have ha:∀e,A.coeff i z p c e=(‖A.coeff i z p c e‖:ℂ):=by
    intro e
    obtain ⟨x,hx,he⟩:=h i z p c e
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hb:∀e,B.coeff z j q e d=(‖B.coeff z j q e d‖:ℂ):=by
    intro e
    obtain ⟨x,hx,he⟩:=k z j q e d
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  refine ⟨∑e:Fin 3,‖A.coeff i z p c e‖*‖B.coeff z j q e d‖,by positivity,?_⟩
  change (A.coeff i z p*B.coeff z j q) c d = _
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Complex.ofReal_mul,←ha e,←hb e]

theorem actualEntryNonnegativeOneJan02 [DecidableEq I]:
    ActualEntryNonnegativeJan02
      (ActualCountableColorPath.one (I:=I) (Read:=Read)):=by
  intro i j p c d
  by_cases hij:i=j
  · by_cases hcd:c=d
    · exact ⟨1,by norm_num,by simp [ActualCountableColorPath.one,hij,hcd]⟩
    · exact ⟨0,by norm_num,by simp [ActualCountableColorPath.one,hij,hcd]⟩
  · exact ⟨0,by norm_num,by simp [ActualCountableColorPath.one,hij]⟩

theorem actualEntryNonnegativePowJan02 [DecidableEq I]
    {A:ActualCountableColorPath I I Read}(h:ActualEntryNonnegativeJan02 A)(n:ℕ):
    ActualEntryNonnegativeJan02 (A.pow n):=by
  induction n with
  | zero=>exact actualEntryNonnegativeOneJan02
  | succ n ih=>exact actualEntryNonnegativeMulJan02 h ih

theorem actualEntryDomPowJan02 [DecidableEq I]
    {A B:ActualCountableColorPath I I Read}(u:ActualOldColorPathLiftIso432 A B)
    (h:ActualEntryDominatesJan02 u)(hp:ActualEntryNonnegativeJan02 B)(n:ℕ):
    ActualEntryDominatesJan02 (u.pow n):=by
  induction n with
  | zero=>intro i j p c d;exact le_rfl
  | succ n ih=>exact actualEntryDomMulJan02 u (u.pow n) h ih hp
      (actualEntryNonnegativePowJan02 hp n)

theorem actualEntryDomSeriesJan02 {A B:ℕ→ActualCountableColorPath I J Read}
    (u:∀n,ActualOldColorPathLiftIso432 (A n) (B n))
    (h:∀n,ActualEntryDominatesJan02 (u n))(c:ℕ→ℂ):
    ActualEntryDominatesJan02
      (ActualOldColorPathLiftIso432.series u c (fun n=>(‖c n‖:ℂ))):=by
  intro i j p a b
  rcases p with ⟨n,p⟩
  change ‖c n * (A n).coeff i j p a b‖≤
    ‖(‖c n‖:ℂ) * (B n).coeff i j ((u n).shape i j p) a b‖
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h n i j p a b) (norm_nonneg _)

theorem actualEntryNonnegativeSeriesJan02 {A:ℕ→ActualCountableColorPath I J Read}
    (h:∀n,ActualEntryNonnegativeJan02 (A n))(c:ℕ→ℂ):
    ActualEntryNonnegativeJan02
      (ActualCountableColorPath.series (fun n=>(‖c n‖:ℂ)) A):=by
  intro i j p a b
  rcases p with ⟨n,p⟩
  obtain ⟨x,hx,he⟩:=h n i j p a b
  exact ⟨‖c n‖*x,by positivity,by simp [ActualCountableColorPath.series,
    Matrix.smul_apply,smul_eq_mul,he]⟩

section Spin
open Step17Source.Occupied.HardTwo
variable {N:ℕ+}
theorem actualEntryDomSpinSpatialJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualEntryDominatesJan02 (actualColorSpinSpatialLiftIsoJan02 u g t):=by
  intro i j p c d
  rcases p with ⟨s,v,p⟩
  simp only [actualStationarySpinSpatialPush,actualColorSpinSpatialLiftIsoJan02,
    Equiv.sigmaCongrRight_apply,Matrix.smul_apply,smul_eq_mul,norm_mul,
    norm_starRingEnd]
  exact mul_le_mul_of_nonneg_left (h _ _ p c d) (by positivity)

theorem actualEntryDomSpinRealityJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u):
    ActualEntryDominatesJan02 (actualColorSpinRealityLiftIsoJan02 u):=by
  intro i j p c d
  rcases p with ⟨s,v,p⟩
  simp only [actualStationarySpinRealityImage,actualColorSpinRealityLiftIsoJan02,
    Equiv.sigmaCongrRight_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,norm_mul,norm_starRingEnd]
  exact mul_le_mul_of_nonneg_left (h _ _ p c d) (by positivity)

theorem actualEntryDomSpinRealityAverageJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualEntryDominatesJan02 u):
    ActualEntryDominatesJan02 (actualColorSpinRealityAverageLiftIsoJan02 u):=
  actualEntryDomScaleJan02 _ (actualEntryDomAddJan02 u
    (actualColorSpinRealityLiftIsoJan02 u) h (actualEntryDomSpinRealityJan02 u h)) _ _ le_rfl
end Spin

end
end Step17Source.Occupied.Marked
