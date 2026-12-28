import XuGap.FifthLift
import XuGap.RealCutoff

/-!
# The fifth-power lift for components of the continuum multiplet

The input upper bound at small energy can have any positive endpoint.
The original polynomial bound fills in the interval up to one and
controls arbitrarily high energies.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
  (A : PointForm S.resolution.pieces)

def originOp (e : ℝ) := physicalPoint A e 0

theorem origin_growth {e₀ C : ℝ} (he : 0 < e₀)
    (h : ∀ e, 0 < e → e ≤ e₀ → ‖originOp A e‖ ≤ C * e^5) :
    ∃ B n, FieldGrowth (originOp A) 5 B n := by
  let B := max (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^5))
  have hB := le_max_left (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^5))
  have hc := fieldConstant_nonneg A
  refine ⟨B,fieldDegree A,by norm_num,hc.trans hB,?_,?_⟩
  · intro e h0 h1
    rw [show (5:ℝ) = ((5 : ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rcases le_total e e₀ with h' | h'
    · exact (h e h0 h').trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    have hk : fieldConstant A * 2^(fieldDegree A) / e₀^5 ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (physicalPoint_bound A h0.le 0).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 2) _) hc).trans
        (((div_le_iff₀ (by positivity : 0 < e₀^5)).mp hk).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h' _) (hc.trans hB))))
  · intro e h1
    have h0 := zero_le_one.trans h1
    exact (physicalPoint_bound A h0 0).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem physical_lift {i : κ → ι}
    (h : ∀ j, ∃ e₀ C : ℝ, 0 < e₀ ∧
      ∀ e, 0 < e → e ≤ e₀ → ‖originOp (F.form (i j)) e‖ ≤ C * e^5)
    (ha : ∀ j, F.conjugate (i j) = i j) (hg : S.cut 0 F.vacuum = F.vacuum)
    (hs : ∀ j, SmearIdentities F (i j) (originOp (F.form (i j))))
    (hv : ∀ j, StrictVacuum (originOp (F.form (i j))) F.vacuum)
    (hm : ∀ j, UniformBall lowScales (fun e => S.cut e) F.vacuum (bandTests F (i j))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ E in 𝓝[>] (0:ℝ),
      magnitude (fun j => originOp (F.form (i j))) E ≤ δ * E^5 := by
  refine tensor_little_o ?_ (fun j => physicalPoint_cut (F.form (i j)) 0) ha hg hs hv hm
  intro j
  obtain ⟨e₀,C,he,hc⟩ := h j
  exact origin_growth _ he hc

#print axioms XuGap.origin_growth
#print axioms XuGap.physical_lift

end XuGap
