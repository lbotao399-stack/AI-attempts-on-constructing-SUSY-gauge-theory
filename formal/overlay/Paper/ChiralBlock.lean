import Paper.Target

/-! # The two entries of each chiral charge block -/

namespace Paper.FlatMode
open Matrix
lemma half (u : Bool) (s t : Fin 4) :
    (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t =
      !![0,(if u then 1 else 0 : ℂ),0,0;(if u then -1 else 0 : ℂ),0,0,0;
        0,0,0,(if u then 0 else -1 : ℂ);0,0,(if u then 0 else 1 : ℂ),0] s t := by
  fin_cases s <;> fin_cases t <;> cases u <;>
    simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num

end Paper.FlatMode
