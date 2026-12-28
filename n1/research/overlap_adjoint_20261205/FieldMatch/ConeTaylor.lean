import ConeEndpoint

/-! # Raw jets at positive time -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {F : ℕ → ℝ → ℂ} {x s : ℝ} {q : ℂ}

/-- The fourth Taylor polynomial of the raw matrix element, centred at s. -/
def cone_taylor (F : ℕ → ℝ → ℂ) (x s : ℝ) : ℂ :=
  F 0 s + ((x-s:ℝ):ℂ) * F 1 s + ((x-s:ℝ):ℂ)^2 * F 2 s / 2 +
    ((x-s:ℝ):ℂ)^3 * F 3 s / 6 + ((x-s:ℝ):ℂ)^4 * F 4 s / 24

def cone_kernel (F : ℕ → ℝ → ℂ) (x s : ℝ) : ℂ :=
  ((x-s:ℝ):ℂ)^4 * (F 5 s / 24)

theorem cone_taylor_diagonal (F : ℕ → ℝ → ℂ) (x : ℝ) :
    cone_taylor F x x = F 0 x := by simp [cone_taylor]

theorem cone_kernel_zero (F : ℕ → ℝ → ℂ) (s : ℝ) :
    cone_kernel F 0 s = (s:ℂ)^4 * (F 5 s / 24) := by
  unfold cone_kernel
  push_cast
  ring

theorem cone_taylor_deriv (x : ℝ)
    (d : ∀ i : ℕ, i < 5 → HasDerivAt (F i) (F (i+1) s) s) :
    HasDerivAt (cone_taylor F x) (cone_kernel F x s) s := by
  have p : HasDerivAt (fun t : ℝ => ((x-t:ℝ):ℂ)) (-1) s := by
    simpa using ((hasDerivAt_id' s).const_sub x).ofReal_comp
  have h (i : ℕ) : HasDerivAt (fun t : ℝ => ((x-t:ℝ):ℂ)^i)
      ((i:ℂ) * ((x-s:ℝ):ℂ)^(i-1) * (-1)) s := by
    simpa using (((hasDerivAt_id' s).const_sub x).pow i).ofReal_comp
  have z := ((((d 0 (by decide)).add (p.mul (d 1 (by decide)))).add
    (((h 2).mul (d 2 (by decide))).div_const (2:ℂ))).add
    (((h 3).mul (d 3 (by decide))).div_const (6:ℂ))).add
    (((h 4).mul (d 4 (by decide))).div_const (24:ℂ))
  convert z using 1
  unfold cone_kernel
  norm_num
  ring

theorem cone_taylor_continuous (x : ℝ)
    (p : ∀ i : ℕ, i ≤ 5 → ContinuousOn (F i) (Ioc 0 1)) :
    ContinuousOn (cone_taylor F x) (Ioc 0 1) := by
  have a := p 0 (by decide)
  have b := p 1 (by decide)
  have c := p 2 (by decide)
  have d := p 3 (by decide)
  have e := p 4 (by decide)
  unfold cone_taylor
  fun_prop

theorem cone_taylor_integral (p : ∀ i : ℕ, i ≤ 5 → ContinuousOn (F i) (Ioc 0 1))
    (d : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i : ℕ, i < 5 → HasDerivAt (F i) (F (i+1) s) s)
    (x : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    cone_taylor F x s = cone_taylor F x 1 - ∫ t in s..1, cone_kernel F x t := by
  have sub : Icc s 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hs.1.trans_le h.1,h.2⟩
  have r : ContinuousOn (cone_kernel F x) (Ioc 0 1) := by
    have e := p 5 (by decide)
    unfold cone_kernel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    ((cone_taylor_continuous x p).mono sub)
    (fun t ht => cone_taylor_deriv x (d t ⟨hs.1.trans ht.1,ht.2⟩))
    ((r.mono sub).intervalIntegrable_of_Icc hs.2)]
  abel

#print axioms XuGap.EnergyUnits.cone_taylor_diagonal
#print axioms XuGap.EnergyUnits.cone_kernel_zero
#print axioms XuGap.EnergyUnits.cone_taylor_deriv
#print axioms XuGap.EnergyUnits.cone_taylor_continuous
#print axioms XuGap.EnergyUnits.cone_taylor_integral

end EnergyUnits
end XuGap
