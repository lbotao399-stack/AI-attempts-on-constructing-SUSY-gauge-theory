import ChargeLimit.Future

/-! Propagation to the origin needs only the time direction and one
future null direction. No assumption of a mass gap is required. -/
noncomputable section
open Paper Filter ChargeLimit.Physical
open scoped InnerProductSpace Topology
namespace ChargeLimit.Spectrum

def right : Spatial := Pi.single 0 1
def e : X := EuclideanSpace.single 3 1
def ray : X := point right + e

lemma norm_right (s : ℝ) : s ≤ ‖s • right‖ := by
  have h := norm_le_pi_norm (s • right) 0
  simp only [right,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

lemma e_future : Future e := by
  intro p hp _
  simpa [lorentzForm,e,metric,Fin.sum_univ_four] using hp

lemma ray_future : Future ray := by
  intro p hp hq
  have h : p 0 ≤ p 3 := by
    simp [lorentzForm,metric,Fin.sum_univ_four] at hq
    nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]
  have hr : point right = (EuclideanSpace.single (0:Fin 4) 1 : X) := by
    ext i
    cases i using Fin.lastCases with
    | last => change point right 3 = _; simp
    | cast i => rw [point_space]; fin_cases i <;> simp [right]
  rw [ray,hr]
  simp [lorentzForm,metric,Fin.sum_univ_four,e]
  linarith

lemma location (s : ℝ) : point (s • right) = s • point right := by
  ext i
  cases i using Fin.lastCases with
  | last => change point (s • right) 3 = (s • point right) 3; simp
  | cast i => simp

variable {T : QuantumTheory}

/-- A coefficient vanishing in a distant spacelike strip vanishes at zero. -/
theorem from_strip (W : IsWightman T) (u w : T.H) {R : ℝ}
    (h : ∀ s : ℝ, R < s → ∀ t : ℝ, |t| < 1 →
      coefficient (T:=T) u w (point (s • right) + atTime t) = 0) :
    ⟪u,w⟫_ℂ = 0 := by
  have h₁ (s : ℝ) (hs : R < s) :
      coefficient (T:=T) u w ((0:X) + s • ray) = 0 := by
    apply line_zero W u w e_future _ (x:=-s)
    have ht : ∀ᶠ t in 𝓝 (-s), |s+t| < 1 :=
      (continuous_const.add continuous_id).abs.continuousAt.eventually
        (gt_mem_nhds (by simp : |s + -s| < 1))
    refine ht.mono fun t ht => ?_
    have he : (0:X) + s • ray + t • e = point (s • right) + atTime (s+t) := by
      rw [zero_add,ray,smul_add,add_assoc,← add_smul,location]; rfl
    rw [he]
    exact h s hs _ ht
  have h₂ := line_zero W u w ray_future 0 (x:=R+1)
    ((lt_mem_nhds (show R < R+1 by linarith)).mono h₁)
  rw [coefficient,W.poincare_one] at h₂
  exact h₂

end ChargeLimit.Spectrum
