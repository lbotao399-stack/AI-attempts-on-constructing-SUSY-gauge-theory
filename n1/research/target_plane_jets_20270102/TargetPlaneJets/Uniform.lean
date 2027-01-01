import TargetPlaneJets.Normalize

/-! A summable majorant on every bounded set of real momenta. The original test support and the cutoff margin are fixed. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
open Step16Joint
variable {a : Chart d} {δ : ℝ}
variable {T : Trans r → Test d →L[ℂ] ℂ}
def Prices (a : Chart d) (δ : ℝ) (T : Trans r → Test d →L[ℂ] ℂ) :=
  ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z f Y,
    Fits a δ f → Size m f Y → lengthScale z ^ (k+(r+1)) * ‖T z f‖ ≤ C * Y

def term (T : Trans r → Test d →L[ℂ] ℂ) (l : List (Fin r)) (z : Trans r) (p : Chart r) :=
  T z (wave χ hc (shift_smooth hb (vector z)) l p)

theorem term_norm (T : Trans r → Test d →L[ℂ] ℂ) (l : List (Fin r))
    (z : Trans r) (p : Chart r) :
    ‖term χ hc hb T l z p‖ = lengthScale z ^ l.length *
      ‖T z (core χ hc hb l (params (vector z) (lengthScale z) p))‖ := by
  have h : 0 < lengthScale z := zero_lt_one.trans_le (length_ge z)
  rw [term,scaled χ hc hb _ _ h,map_smul,norm_smul,norm_mul,pure_phase,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,mul_one]

theorem envelope (s : Fits a δ χ) (q : Prices a δ T) (l : List (Fin r)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z p, ‖p‖ ≤ R →
      ‖term χ hc hb T l z p‖ ≤ B * summand r z := by
  obtain ⟨m,C,c,y⟩ := q l.length
  obtain ⟨Y,v,w⟩ := compact_price χ hc hb l R m
  refine ⟨C*Y,mul_nonneg c v,?_⟩
  intro z p e
  have j := y z _ Y (core_fit χ hc hb s l _) (w z p e)
  rw [term_norm,summand,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  rw [pow_add] at j
  exact j

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Prices
#print axioms TargetPlaneJets.term
#print axioms TargetPlaneJets.term_norm
#print axioms TargetPlaneJets.envelope
