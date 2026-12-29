import XuGap.OriginalNativeWholePredictorRoster944
import XuGap.OriginalNativeRawLinkMarginal944

/-! Actual chronological §7.1 complete predictor/tag and link law.
Unlike a retained raw cylinder, this observer receives the entire
site/bond/TREE assignment and every physical sampled link, so it can
depend on the actual tree slice and predicates. No independence of Q
from omitted tags, no sign/Pf normalization, no interacting source
occurrence is asserted. The full actual repair/priority/frame history
must be retained additionally if its coefficient uses it. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRawRead944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)

variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}

structure CompleteRawStep (S O:Type*) (y:ℝ) where
  U : S→Config n
  s : S→Config n→Site m→A→ℝ
  b : S→Config n→(Site m→A)→Link m→B→ℝ
  t : S→Config n→(Site m→A)→(Link m→B)→T→ℝ
  Q : S→OriginalWholeTag944 m A B T→K→SU2
  out : S→OriginalWholeTag944 m A B T→(K→SU2)→O
  hs : ∀ x j,∑ a,s x (U x) j a=1
  hb : ∀ x i e,∑ j,b x (U x) i e j=1
  ht : ∀ x i j,∑ k,t x (U x) i j k=1
  Adm : (O→ℂ)→Prop
  integral : ∀ x F,Adm F→∀ R,
    Integrable (fun V:K→SU2=>F (out x R V)*
      (originalRawRosterDensity944 y (Q x R) V:ℂ))
      (Measure.pi fun _ :K=>gaugeHaar)

def CompleteRawStep.read (D:CompleteRawStep (n:=n) (m:=m)
    (A:=A) (B:=B) (T:=T) (K:=K) S O y) (F:O→ℂ) (x:S):ℂ:=
  ∑ R:OriginalWholeTag944 m A B T,
    (∫ V:K→SU2,F (D.out x R V)*
      (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
      ∂(Measure.pi fun _ :K=>gaugeHaar))*
      (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ)

theorem complete_raw_unit (D:CompleteRawStep (n:=n) (m:=m)
    (A:=A) (B:=B) (T:=T) (K:=K) S O y) (hy:0≤y)(x:S):
    D.read (fun _=>1) x=1:=by
  unfold CompleteRawStep.read
  simp only [one_mul,integral_complex_ofReal,originalRawRosterUnit944 y hy,
    Complex.ofReal_one,one_mul]
  have hW : (∑ R:OriginalWholeTag944 m A B T,
      originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)=1:=
    originalWholeWeightUnit944 (n:=n) (m:=m)
      (fun _=>D.s x (D.U x)) (fun _=>D.b x (D.U x))
      (fun _=>D.t x (D.U x))
      (fun _ j=>D.hs x j) (fun _ i e=>D.hb x i e)
      (fun _ i j=>D.ht x i j) (D.U x)
  rw [←Complex.ofReal_sum,hW,Complex.ofReal_one]

theorem complete_raw_const_mul (D:CompleteRawStep (n:=n) (m:=m)
    (A:=A) (B:=B) (T:=T) (K:=K) S O y) (F:O→ℂ) (c:ℂ) (x:S):
    D.read (fun o=>c*F o) x=c*D.read F x:=by
  unfold CompleteRawStep.read
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  simp only [mul_assoc,integral_const_mul]

theorem complete_raw_add (D:CompleteRawStep (n:=n) (m:=m)
    (A:=A) (B:=B) (T:=T) (K:=K) S O y) (F G:O→ℂ)
    (hF:D.Adm F)(hG:D.Adm G)(x:S):
    D.read (fun o=>F o+G o) x=D.read F x+D.read G x:=by
  unfold CompleteRawStep.read
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro R _
  simp only [add_mul]
  rw [integral_add (D.integral x F hF R) (D.integral x G hG R),add_mul]

theorem complete_raw_finite_sum (D:CompleteRawStep (n:=n) (m:=m)
    (A:=A) (B:=B) (T:=T) (K:=K) S O y) {L:Type*}[Fintype L]
    (F:L→O→ℂ) (hF:∀ l,D.Adm (F l))(x:S):
    D.read (fun o=>∑ l,F l o) x=∑ l,D.read (F l) x:=by
  unfold CompleteRawStep.read
  simp_rw [Finset.sum_mul]
  have h:∀ R:OriginalWholeTag944 m A B T,
      (∫ V:K→SU2, ∑ l,F l (D.out x R V)*
        (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
        ∂(Measure.pi fun _ :K=>gaugeHaar))=
      ∑ l, ∫ V:K→SU2,F l (D.out x R V)*
        (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
        ∂(Measure.pi fun _ :K=>gaugeHaar):=by
    intro R
    exact integral_finset_sum Finset.univ (fun l _=>D.integral x (F l) (hF l) R)
  simp_rw [h,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Omit only unused LINK coordinates, while retaining the entire
physical tag, including the actual tree in each F_R. Q may vary
with every complete tag. No tree probability is discarded. -/
theorem complete_raw_link_marginal {I J:Type*}[Fintype I][Fintype J]
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T)
      (K:=I⊕J) S O y) (hy:0≤y) (F:O→ℂ)(hF:D.Adm F)(x:S)
    (f:OriginalWholeTag944 m A B T→(I→SU2)→ℂ)
    (h:∀ R V,F (D.out x R V)=f R (V∘Sum.inl)):
    D.read F x=∑ R:OriginalWholeTag944 m A B T,
      (∫ V:I→SU2,f R V*
        (originalRawRosterDensity944 y (D.Q x R∘Sum.inl) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ):=by
  unfold CompleteRawStep.read
  apply Finset.sum_congr rfl
  intro R _
  have hi:=D.integral x F hF R
  simp_rw [h R] at hi ⊢
  rw [originalRawRosterMarginal944 y hy (D.Q x R) (f R) hi]

end XuGap.ActualStationaryCompleteRawRead944
end
#print axioms XuGap.ActualStationaryCompleteRawRead944.complete_raw_unit
#print axioms XuGap.ActualStationaryCompleteRawRead944.complete_raw_const_mul
#print axioms XuGap.ActualStationaryCompleteRawRead944.complete_raw_add
#print axioms XuGap.ActualStationaryCompleteRawRead944.complete_raw_finite_sum
#print axioms XuGap.ActualStationaryCompleteRawRead944.complete_raw_link_marginal
