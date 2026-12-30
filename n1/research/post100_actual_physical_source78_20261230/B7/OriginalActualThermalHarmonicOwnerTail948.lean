import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped BigOperators
namespace XuGap.OriginalActualThermalHarmonicOwnerTail948
open ActualFiniteSU2OverlapU01
noncomputable section
variable {R S O:Type} [Fintype R] [Fintype S] [DecidableEq O]

/-- Original actual row occurrence owner (if any), and genuine
originating hard primitive owner; all original row types and seed
occurrences are kept, even with coincident physical anchors.
The kernel is the actual nonnegative anchored hard envelope. -/
def fullH (k:R→S→ℝ) (h:S→ℝ) (b:R) : ℝ :=
  ∑ σ,k b σ*h σ

def localH (rowOwner:R→Option O) (seedOwner:S→O) (k:R→S→ℝ) (h:S→ℝ) (b:R) : ℝ :=
  ∑ σ,if rowOwner b=some (seedOwner σ) then k b σ*h σ else 0

def tailK (rowOwner:R→Option O) (seedOwner:S→O) (k:R→S→ℝ) (b:R) (σ:S) : ℝ :=
  if rowOwner b=some (seedOwner σ) then 0 else k b σ

-- Tail of the actual same-owner cutoff counted by each true
-- originating hard primitive exactly once. No global row factor.
omit [Fintype R] in
theorem ownerTail_exact (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (b:R) :
    fullH k h b-localH rowOwner seedOwner k h b=
      ∑ σ,tailK rowOwner seedOwner k b σ*h σ := by
  unfold fullH localH tailK
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp

theorem ownerTail_total (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (hh:∀ σ,0≤h σ) (ε:ℝ)
    (ht:∀ σ, ∑ b,tailK rowOwner seedOwner k b σ≤ε) :
    (∑ b,(fullH k h b-localH rowOwner seedOwner k h b))≤
      ε*∑ σ,h σ := by
  simp_rw [ownerTail_exact]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun σ _=>mul_le_mul_of_nonneg_right (ht σ) (hh σ))

omit [Fintype R] in
theorem ownerTail_nonneg (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (hk:∀ b σ,0≤k b σ) (hh:∀ σ,0≤h σ) (b:R) :
    0≤fullH k h b-localH rowOwner seedOwner k h b := by
  rw [ownerTail_exact]
  apply Finset.sum_nonneg
  intro σ _
  apply mul_nonneg _ (hh σ)
  unfold tailK
  split <;> simp [hk]

omit [Fintype R] in
theorem localH_nonneg (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (hk:∀ b σ,0≤k b σ) (hh:∀ σ,0≤h σ) (b:R) :
    0≤localH rowOwner seedOwner k h b := by
  unfold localH
  apply Finset.sum_nonneg
  intro σ _
  split <;> simp [mul_nonneg,hk,hh]

/-- Exact scalar harmonic precision weight after the actual
hard prior is eliminated: (w^-1+H/t)^-1. -/
def harmonicWeight (t w H:ℝ) : ℝ := w/(1+w*H/t)

theorem harmonicDifference_exact (t w H Hloc:ℝ)
    (ht:0<t) (hw:0<w) (hh:0≤H) (hl:0≤Hloc) :
    harmonicWeight t w Hloc-harmonicWeight t w H=
      w^2*(H-Hloc)/(t*(1+w*H/t)*(1+w*Hloc/t)) := by
  have h1 : 0<1+w*H/t:=by positivity
  have h2 : 0<1+w*Hloc/t:=by positivity
  unfold harmonicWeight
  field_simp
  ring

theorem harmonicDifference_bound (t w H Hloc:ℝ)
    (ht:0<t) (hw:0<w) (hw1:w≤1) (hl:0≤Hloc) (hHL:Hloc≤H) :
    0≤harmonicWeight t w Hloc-harmonicWeight t w H ∧
      harmonicWeight t w Hloc-harmonicWeight t w H≤(H-Hloc)/t := by
  have hh:=hl.trans hHL
  rw [harmonicDifference_exact t w H Hloc ht hw hh hl]
  have hδ:0≤H-Hloc:=sub_nonneg.mpr hHL
  have h1:1≤1+w*H/t:=by
    have hp:0≤w*H/t:=by positivity
    linarith
  have h2:1≤1+w*Hloc/t:=by
    have hp:0≤w*Hloc/t:=by positivity
    linarith
  have hp:0<t*(1+w*H/t)*(1+w*Hloc/t):=by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ hp).mpr
    have hw2:w^2≤1:=by nlinarith
    calc
      _ ≤ 1*(H-Hloc):=mul_le_mul_of_nonneg_right hw2 hδ
      _ = H-Hloc:=one_mul _
      _ = ((H-Hloc)/t)*t:=by field_simp
      _ ≤ (H-Hloc)/t*(t*(1+w*H/t)*(1+w*Hloc/t)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          t = t*1*1 := by ring
          _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) h2 zero_le_one
            (by positivity)

omit [Fintype R] in
theorem localizedUnit (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (t:ℝ) (b:R) (ho:rowOwner b=none) :
    harmonicWeight t 1 (localH rowOwner seedOwner k h b)=1 := by
  simp [harmonicWeight,localH,ho]

/-- Actual effective weight perturbation is paid by the genuine
originating-anchor tail, not by the number of physical rows. -/
theorem weightedOwnerTail_total (rowOwner:R→Option O) (seedOwner:S→O)
    (k:R→S→ℝ) (h:S→ℝ) (w:R→ℝ) (t ε:ℝ)
    (ht:0<t) (hk:∀ b σ,0≤k b σ) (hh:∀ σ,0≤h σ)
    (hw:∀ b,0<w b) (hw1:∀ b,w b≤1)
    (htail:∀ σ,∑ b,tailK rowOwner seedOwner k b σ≤ε) :
    (∑ b,(harmonicWeight t (w b) (localH rowOwner seedOwner k h b)-
        harmonicWeight t (w b) (fullH k h b)))≤
      (ε/t)*∑ σ,h σ := by
  calc
    _ ≤ ∑ b,(fullH k h b-localH rowOwner seedOwner k h b)/t := by
      apply Finset.sum_le_sum
      intro b _
      exact (harmonicDifference_bound t (w b) _ _ ht (hw b) (hw1 b)
        (localH_nonneg _ _ _ _ hk hh b)
        (sub_nonneg.mp (ownerTail_nonneg _ _ _ _ hk hh b))).2
    _ = (∑ b,(fullH k h b-localH rowOwner seedOwner k h b))/t := by
      rw [Finset.sum_div]
    _ ≤ (ε*∑ σ,h σ)/t := div_le_div_of_nonneg_right
      (ownerTail_total _ _ _ _ hh ε htail) ht.le
    _ = _ := by ring

end
end XuGap.OriginalActualThermalHarmonicOwnerTail948
#print axioms XuGap.OriginalActualThermalHarmonicOwnerTail948.ownerTail_exact
#print axioms XuGap.OriginalActualThermalHarmonicOwnerTail948.ownerTail_total
#print axioms XuGap.OriginalActualThermalHarmonicOwnerTail948.harmonicDifference_exact
#print axioms XuGap.OriginalActualThermalHarmonicOwnerTail948.localizedUnit
#print axioms XuGap.OriginalActualThermalHarmonicOwnerTail948.weightedOwnerTail_total
