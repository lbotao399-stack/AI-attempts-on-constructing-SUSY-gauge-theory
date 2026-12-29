import XuGap.ActualStationaryRawRosterLikelihood948
import XuGap.ActualStationaryCompleteRawRead944

/-! Actual whole R=(site,bond,TREE) plus physical Haar roster. Exact
raw y-only likelihood first/second conditional moments are independent
of the same held x, and arbitrary signed source F remains inside the
same complete reader. No fresh fitted step or source derivative. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRawLikelihood948
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryRawRosterLikelihood948
variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}

abbrev RawStep:=CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y

theorem whole_weight_unit (D:RawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) (S:=S) (O:=O) (y:=y)) (x:S):
    (∑ R:OriginalWholeTag944 m A B T,originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)=1:=
  originalWholeWeightUnit944 (n:=n) (m:=m)
    (fun _=>D.s x (D.U x)) (fun _=>D.b x (D.U x)) (fun _=>D.t x (D.U x))
    (fun _ j=>D.hs x j) (fun _ i e=>D.hb x i e) (fun _ i j=>D.ht x i j) (D.U x)

theorem whole_likelihood_mean (D:RawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) (S:=S) (O:=O) (y:=y))
    (δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(x:S):
    (∑ R:OriginalWholeTag944 m A B T,
      (∫ V:K→SU2,originalRawRosterDensity944 y (D.Q x R) V*rosterLikelihood y δ (D.Q x R) V
        ∂(Measure.pi fun _ :K=>gaugeHaar))*
        originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)=1:=by
  simp_rw [roster_likelihood_mean y δ hy hy',one_mul]
  exact whole_weight_unit D x

theorem whole_likelihood_second (D:RawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) (S:=S) (O:=O) (y:=y))
    (δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(hy'':0≤y+2*δ)(x:S):
    (∑ R:OriginalWholeTag944 m A B T,
      (∫ V:K→SU2,originalRawRosterDensity944 y (D.Q x R) V*(rosterLikelihood y δ (D.Q x R) V)^2
        ∂(Measure.pi fun _ :K=>gaugeHaar))*
        originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)=
      (originalNativeBondZ944 (y+2*δ)*originalNativeBondZ944 y/
        (originalNativeBondZ944 (y+δ))^2)^(Fintype.card K):=by
  simp_rw [roster_likelihood_second y δ hy hy' hy'']
  rw [←Finset.mul_sum,whole_weight_unit D x,mul_one]

theorem whole_signed_likelihood_read (D:RawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) (S:=S) (O:=O) (y:=y))
    (δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(F:O→ℂ)(x:S):
    (∑ R:OriginalWholeTag944 m A B T,
      (∫ V:K→SU2,F (D.out x R V)*
        (originalRawRosterDensity944 y (D.Q x R) V:ℂ)*(rosterLikelihood y δ (D.Q x R) V:ℂ)
        ∂(Measure.pi fun _ :K=>gaugeHaar))*
        (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ))=
    ∑ R:OriginalWholeTag944 m A B T,
      (∫ V:K→SU2,F (D.out x R V)*(originalRawRosterDensity944 (y+δ) (D.Q x R) V:ℂ)
        ∂(Measure.pi fun _ :K=>gaugeHaar))*
        (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ):=by
  apply Finset.sum_congr rfl
  intro R _
  congr 1
  apply integral_congr_ae
  filter_upwards [] with V
  rw [mul_assoc,←Complex.ofReal_mul,roster_likelihood_density y δ hy hy']

end XuGap.ActualStationaryCompleteRawLikelihood948
end
#print axioms XuGap.ActualStationaryCompleteRawLikelihood948.whole_weight_unit
#print axioms XuGap.ActualStationaryCompleteRawLikelihood948.whole_likelihood_mean
#print axioms XuGap.ActualStationaryCompleteRawLikelihood948.whole_likelihood_second
#print axioms XuGap.ActualStationaryCompleteRawLikelihood948.whole_signed_likelihood_read
