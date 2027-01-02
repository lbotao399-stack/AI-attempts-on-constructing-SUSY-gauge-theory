import Paper.ChiralBlock
import Paper.SiteModes
import Paper.NullScaling

/-! # Restricting the physical insertions to the eight modes

Each bilinear has degree at most two. Its constant subtraction and
the third color give no quadratic term under null-mode scaling. -/

namespace Paper.FlatMode
open Matrix Berezin
noncomputable section
variable {N : ℕ+} (x y : Lattice N) (U : GaugeField (N*2))

/-- The two surviving pairs on one chiral half, before the factor from C. -/
def two (s t : Fin 4) : Grassmann N :=
    gen (x,s,(0:Fin 3)) * gen (x,t,(0:Fin 3)) +
    gen (x,s,(1:Fin 3)) * gen (x,t,(1:Fin 3))

lemma reversed (s t) : two x t s = -two x s t := by
  unfold two
  rw [gen_swap (x,t,(0:Fin 3)),gen_swap (x,t,(1:Fin 3)),neg_add]

set_option maxHeartbeats 600000 in
theorem bilinear (u : Bool) :
    Leading (modes N * read x) 2 (latticeField y U (.bilinear u))
      (if u then (2:ℂ) • two x 0 1 else (-2:ℂ) • two x 2 3) := by
  let P := modes N * read x
  have l (s : Fin 4) (a : Fin 3) : Leading P 1 (gluino (y,s,a))
      (if a=2 then 0 else gen (x,s,a)) := by
    rw [← projection x y s a]
    exact Leading.generator P _
  have q (s t : Fin 4) : Leading P 2
      (∑ a, (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t •
        (gluino (y,s,a) * gluino (y,t,a)))
      ((chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t • two x s t) := by
    rw [← Finset.smul_sum]
    apply Leading.smul
    have v := Leading.sum Finset.univ fun a => (l s a).mul (l t a)
    simpa [Fin.sum_univ_three,two,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide] using v
  have k := Leading.sum Finset.univ fun s => Leading.sum Finset.univ (q s)
  have z := ((Leading.one P).smul (6:ℂ)).raise (by decide : 0<2)
  have c : (6:ℂ) • (1:Grassmann N) = (6:ℕ) • (1:Grassmann N) := by
    simpa only [Nat.cast_ofNat] using Nat.cast_smul_eq_nsmul ℂ 6 (1:Grassmann N)
  rw [c] at z
  have e := k.sub z
  rw [sub_zero] at e
  rw [latticeField]
  convert e using 1
  simp only [half,Fin.sum_univ_four]
  cases u
  · simp
    rw [reversed x 2 3]
    module
  · simp
    rw [reversed x 0 1]
    module

theorem strength (ρ σ s : Fin 4) :
    Leading (modes N * read x) 1 (latticeField y U (.strength ρ σ s))
      (∑ a, fieldStrength U y ρ σ a • (if a=2 then 0 else gen (x,s,a))) := by
  rw [latticeField]
  refine Leading.sum _ fun a => Leading.smul ?_ _
  rw [← projection x y s a]
  exact Leading.generator _ _

end
end Paper.FlatMode
