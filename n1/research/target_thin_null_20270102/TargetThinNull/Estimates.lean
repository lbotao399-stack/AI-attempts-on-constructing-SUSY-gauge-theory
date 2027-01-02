import TargetThinNull.Powers

/-! Use the signed equation with the empty word before taking absolute values. The large scalar receives no bound. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def estimates (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) (q : Word X.R) (C K d : ℝ) : Prop :=
  let z := ‖vacuum (N m n) (β m n) c‖
  let x := (N m n : ℝ) / p m
  let I := @latticeIntegral (N m n) (β m n) c
  ∃ (s : ℂ) (R G : Observable (N m n)), identities X c β m n D q s R G ∧
    I R = 0 ∧
    ‖I (R * insertion X m n q)‖ ≤ C * (x^K * Real.exp (-d*x)) * z ∧
    ‖I (G * insertion X m n q)‖ ≤ C * x^(-(1/20 : ℝ)) * z ∧
    ‖I G‖ ≤ C * x^(-(1/20 : ℝ)) * z

theorem combine {D : SumOf X.R} {q : Word X.R} {C K d ε : ℝ}
    (h : estimates X c β m n D q C K d)
    (u : 0 ≤ C) (a : 0 < p m)
    (small : meshCost C K d ((N m n : ℝ) / p m) ≤ ε) :
    ∃ s : ℂ, scalarTest X c β m n D q s ε := by
  obtain ⟨s,R,G,⟨hs,ht⟩,hr,e,f,g⟩ := h
  let v := ‖vacuum (N m n) (β m n) c‖
  have z : 0 ≤ v := norm_nonneg _
  have t := mul_le_mul_of_nonneg_right small z
  rw [meshCost,add_mul] at t
  refine ⟨-s,?_,?_⟩
  · rw [hs]
    exact (norm_sub_le ..).trans ((add_le_add e f).trans t)
  · rw [ht,hr,zero_sub,norm_neg]
    exact g.trans ((le_add_of_nonneg_left (by positivity)).trans t)

end
end TargetThinNull

#print axioms TargetThinNull.estimates
#print axioms TargetThinNull.combine
