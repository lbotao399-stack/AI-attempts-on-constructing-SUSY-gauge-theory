import XuGap.Sprint01CurveDerivative
import XuGap.Sprint01PairInsertion

/-!
# Real link variation, with the original order of all measured rows

A skew tangent contributes the positive half of the appended pair.
This proves the sign on the polynomial itself, including on its zero
locus. No link derivative of a chosen occupied frame is needed.
-/
noncomputable section
namespace XuGap.Sprint01
open Filter Topology Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ} [NeZero n] {γ : ℝ → Config n} {A : Op n} {m β : ℝ}

namespace Along
variable (d : Along γ m A)
include d

theorem restoreDerivative (z : Test (Slot n)) (a : Bra (Slot n)) :
    HasDerivAt (fun t => fieldKet (γ t) m (raw (z ᵥ* majoranaMatrix (γ t) m) a))
      (d.velocity (raw (z ᵥ* majoranaMatrix (γ 0) m) a) +
        fieldKet (γ 0) m (raw (z ᵥ* A) a)) 0 := by
  simp_rw [rowCoordinates]
  simp only [← sum_add_distrib]
  apply HasDerivAt.sum
  intro k _
  apply HasDerivAt.sum
  intro j _
  have h := ((d j k).const_mul (z j)).mul (d.derivative (raw (unitRow k) a))
  rw [add_comm]
  exact h

variable (h : ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity β (γ t) ≠ 0)
include h

theorem linearResponse (z : Test (Slot n)) (a : Bra (Slot n)) :
    d.velocity (remove z a) = d.velocity (raw (z ᵥ* majoranaMatrix (γ 0) m) a) +
      fieldKet (γ 0) m (raw (z ᵥ* A) a) := by
  apply (d.derivative (remove z a)).unique
  apply (d.restoreDerivative z a).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  exact (field_contract (m := m) ht z a).symm

theorem identify (e : Even n) : d.velocity = appendPair A (fieldKet (γ 0) m) := by
  apply sub_eq_zero.mp
  apply volume_vanish
  · intro z
    refine ⟨-(z ᵥ* majoranaMatrix (γ 0) m), fun a => ?_⟩
    have hv (u b) : fieldKet (γ 0) m (remove u b) =
        fieldKet (γ 0) m (raw (u ᵥ* majoranaMatrix (γ 0) m) b) :=
      (field_contract (m := m) h.self_of_nhds u b).symm
    rw [LinearMap.sub_apply, d.linearResponse h z a,
      appendContract _ _ _ hv (d.skew h), map_neg, LinearMap.neg_apply, map_neg, neg_neg,
      LinearMap.sub_apply]
    abel
  · rw [LinearMap.sub_apply, d.velocityTop e, appendTop, sub_zero]

theorem pairVariation (e : Even n) (w i : Slot n) :
    HasDerivAt (fun t => fieldWord (γ t) m 2 ![unitRow w,unitRow i])
      ((2:ℂ)⁻¹ * contract A (fun j k => fieldWord (γ 0) m 4
        ![unitRow w, unitRow i, unitRow j, unitRow k])) 0 := by
  have hv := d.derivative (twoBlade w i)
  rw [d.identify h e, appendMeasured] at hv
  simpa only [twoBlade, fourRead, fourBlade, field_read] using hv

end Along

theorem massiveAlong (m : ℝ) (B : Op n)
    (hd : ∀ i j, HasDerivAt (fun t => overlap (γ t) i j) (B i j) 0) :
    Along γ m ((1-(m:ℂ)) • (charge * B)) := by
  intro i j
  simp only [majoranaMatrix, massive, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Finset.mul_sum]
  apply HasDerivAt.sum
  intro k _
  have h := ((((hd k j).const_mul (1-(m:ℂ))).const_add
    ((m:ℂ) * (1:Op n) k j)).const_mul (charge i k))
  rw [mul_left_comm (1-(m:ℂ))]
  exact h

theorem linkPair (e : Even n) (m : ℝ) (B : Op n)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity β (γ t) ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun t => overlap (γ t) i j) (B i j) 0) (w i : Slot n) :
    HasDerivAt (fun t => fieldWord (γ t) m 2 ![unitRow w,unitRow i])
      ((2:ℂ)⁻¹ * ((1-(m:ℂ)) * contract (charge * B : Op n)
        (fun j k => fieldWord (γ 0) m 4 ![unitRow w, unitRow i, unitRow j, unitRow k]))) 0 := by
  have hv := (massiveAlong m B hd).pairVariation h e w i
  simp only [contract, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hv
  exact hv

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Along.restoreDerivative
#print axioms XuGap.Sprint01.Along.linearResponse
#print axioms XuGap.Sprint01.Along.identify
#print axioms XuGap.Sprint01.Along.pairVariation
#print axioms XuGap.Sprint01.massiveAlong
#print axioms XuGap.Sprint01.linkPair
