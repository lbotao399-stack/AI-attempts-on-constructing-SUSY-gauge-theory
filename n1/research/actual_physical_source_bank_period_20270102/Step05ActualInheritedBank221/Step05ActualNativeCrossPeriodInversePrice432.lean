import Step05ActualNativeCrossPeriodInverseCore432

/-! Before-period price for the exact two-period window identity:
entry difference on the common finite window and true exterior inverse
tails on both physical periods. Each tail uses one full matrix row/col
mass and one inverse row/col; no cardinal or determinant ratio. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {I J W:Type}[Fintype I][Fintype J][Fintype W][DecidableEq I][DecidableEq J]
variable (A:Matrix I I ℝ)(B:Matrix J J ℝ)(U:Matrix I I ℝ)(V:Matrix J J ℝ)
variable (e:W↪I)(f:W↪J)
theorem rawTopNativeCrossWindowInversePrice432(x y:W)(hUA:U*A=1)(hBV:B*V=1)
    (a b E tL tR:ℝ)(ha:0≤a)(hb:0≤b)(hE:0≤E)
    (hU:∑i:I,|U (e x) i|≤a)(hV:∑j:J,|V j (f y)|≤a)
    (hA:∀j:I,∑i:I,|A i j|≤b)(hB:∀i:J,∑j:J,|B i j|≤b)
    (hD:∀i j:W,|B (f i) (f j)-A (e i) (e j)|≤E)
    (hTL:∀i∈(Finset.univ:Finset I)\(Finset.univ.image e),|U (e x) i|≤tL)
    (hTR:∀j∈(Finset.univ:Finset J)\(Finset.univ.image f),|V j (f y)|≤tR)
    (htL:0≤tL)(htR:0≤tR):
    |U (e x) (e y)-V (f x) (f y)|≤a*a*E+a*b*(tL+tR):=by
  classical
  have hU':(∑i:W,|U (e x) (e i)|)≤a:=by
    exact (rawTopNativeFiniteWindowSubsum432 e (fun i=>|U (e x) i|) (fun _=>abs_nonneg _)).trans hU
  have hV':(∑j:W,|V (f j) (f y)|)≤a:=by
    exact (rawTopNativeFiniteWindowSubsum432 f (fun j=>|V j (f y)|) (fun _=>abs_nonneg _)).trans hV
  have hTerm:|rawTopNativeCrossWindowDifference432 A B U V e f x y|≤a*a*E:=by
    unfold rawTopNativeCrossWindowDifference432
    calc
      _≤∑i:W,∑j:W,|U (e x) (e i)| *E*|V (f j) (f y)|:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _=>?_ )
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _=>?_ )
        rw [abs_mul,abs_mul]
        gcongr
        exact hD i j
      _=(∑i:W,|U (e x) (e i)|)*(∑j:W,|V (f j) (f y)|)*E:=by
        simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul hU' hV' (Finset.sum_nonneg fun _ _=>abs_nonneg _) ha) hE
  have hRight:|rawTopNativeCrossWindowTailRight432 B U V e f x y|≤a*b*tR:=by
    unfold rawTopNativeCrossWindowTailRight432
    calc
      _≤∑i:W,∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),|U (e x) (e i)| *|B (f i) j| *tR:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _=>?_ )
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj=>?_ )
        rw [abs_mul,abs_mul]
        gcongr
        exact hTR j hj
      _=∑i:W,|U (e x) (e i)| *(∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),|B (f i) j|)*tR:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum,Finset.sum_mul]
      _≤∑i:W,|U (e x) (e i)| *b*tR:=by
        apply Finset.sum_le_sum
        intro i _
        have h:∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),|B (f i) j|≤b:=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans (hB (f i))
        gcongr
      _≤_:=by rw [←Finset.sum_mul,←Finset.sum_mul];gcongr
  have hLeft:|rawTopNativeCrossWindowTailLeft432 A U V e f x y|≤a*b*tL:=by
    unfold rawTopNativeCrossWindowTailLeft432
    calc
      _≤∑j:W,∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),tL*|A i (e j)| *|V (f j) (f y)|:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _=>?_ )
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi=>?_ )
        rw [abs_mul,abs_mul]
        gcongr
        exact hTL i hi
      _=∑j:W,tL*(∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),|A i (e j)|)*|V (f j) (f y)|:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum,Finset.sum_mul]
      _≤∑j:W,tL*b*|V (f j) (f y)|:=by
        apply Finset.sum_le_sum
        intro j _
        have h:∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),|A i (e j)|≤b:=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans (hA (e j))
        gcongr
      _≤_:=by rw [←Finset.mul_sum];nlinarith [mul_le_mul_of_nonneg_left hV' (mul_nonneg htL hb)]
  rw [rawTopNativeCrossWindowInverseIdentity432 A B U V e f x y hUA hBV]
  calc
    _≤|rawTopNativeCrossWindowDifference432 A B U V e f x y|+
        |rawTopNativeCrossWindowTailRight432 B U V e f x y|+
        |rawTopNativeCrossWindowTailLeft432 A U V e f x y|:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le ..).trans (by rw [abs_neg];gcongr;exact abs_add_le ..)
    _≤_:=by linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossWindowInversePrice432
