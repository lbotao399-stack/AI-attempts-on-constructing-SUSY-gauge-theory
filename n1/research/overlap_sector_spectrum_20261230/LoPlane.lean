import LoRawClaim

/-!
# Turning a bounded word high enough above the reflecting plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W}

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_norm (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_period : phase (2*Real.pi) = 1 := by
  simp [phase]

theorem above (m : Motions P) {w : W} {B : ℝ}
    (h : ∀ z ∈ P.foot w, ‖z‖ < B) {c : ℂ} (j : B < c.re) (a : ℝ) :
    Positive P (P.shift c (P.turn a w)) := by
  intro u hu
  obtain ⟨y,hy,rfl⟩ := m.shift_foot _ _ hu
  obtain ⟨z,hz,rfl⟩ := m.turn_foot _ _ hy
  have e : |(phase a * z).re| < B :=
    (Complex.abs_re_le_norm _).trans_lt (by rw [norm_mul,phase_norm,one_mul];exact h _ hz)
  rw [Complex.add_re]
  linarith [(abs_lt.mp e).1]

theorem around (m : Motions P) (w : W) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ a s : ℝ, |s| < δ →
      Positive P (P.turn s (circle P w c a)) := by
  obtain ⟨B,p,h⟩ := m.bounded w
  let c := B+1
  have k : ContinuousAt (fun s => (phase s * c).re) 0 := by unfold phase;fun_prop
  have j : B < (phase 0 * c).re := by rw [phase_zero,one_mul,Complex.ofReal_re];dsimp [c];linarith
  obtain ⟨δ,q,e⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt k j)
  refine ⟨c,δ,by unfold c;linarith,q,?_⟩
  intro a s hs
  rw [circle,m.interchange,m.turn_add]
  exact above m h (e (by simpa [Real.dist_eq] using hs)) _

#print axioms LorentzRaw.phase_zero
#print axioms LorentzRaw.phase_norm
#print axioms LorentzRaw.phase_period
#print axioms LorentzRaw.above
#print axioms LorentzRaw.around
end LorentzRaw
