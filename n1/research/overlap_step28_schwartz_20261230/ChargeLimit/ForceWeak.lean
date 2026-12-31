import ChargeLimit.ForceWindow

/-! Bound the whole local force by the actual weight on a small
six-plaquette read. The factor t and the complex coupling scale are explicit. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def mild (e : Edge (N*2)) (U : GaugeField (N*2)) (d : ℝ) :=
  ∀ p ∈ incident e, chord (loop p U) ≤ d

theorem all_cutoffs (J : Window c) (z : ℂ) (h : mild e U J.R) :
    c 1/2 * envelope e z c U ≤ 6 * ‖density z c U‖ := by
  unfold envelope
  rw [Finset.mul_sum]
  have h' := Finset.sum_le_sum (s:=incident e) fun p hp =>
    recovered J (on_face hp) z U (h p hp)
  simpa only [Finset.sum_const,nsmul_eq_mul,six_faces,Nat.cast_ofNat] using h'

theorem uniform (K : Collar c) (J : Window c) (r : Bool) (a : Fin 3) (z : ℂ)
    {d : ℝ} (d0 : 0 ≤ d) (hd : d ≤ J.R) (h : mild e U d) :
    c 1/2 * ‖force r e a z c U‖ ≤
      6 * ((‖z‖+2) * K.C * d) * ‖density z c U‖ := by
  have hc := J.valid.one
  have hk := K.pos
  have l := all_cutoffs J z (e:=e) (U:=U) (fun p hp => (h p hp).trans hd)
  refine (mul_le_mul_of_nonneg_left (localized K r e a z U h) (half_pos hc).le).trans ?_
  calc
    _ = ((‖z‖+2) * K.C * d) * (c 1/2 * envelope e z c U) := by ring
    _ ≤ ((‖z‖+2) * K.C * d) * (6 * ‖density z c U‖) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

theorem weak_scale (K : Collar c) (J : Window c) (r : Bool) (a : Fin 3) (z : ℂ)
    {t B : ℝ} (ht : 0 < t) (hb : 0 ≤ B) (hz : 1 ≤ ‖z‖)
    (hs : t*B ≤ J.R) (h : mild e U (t*B)) :
    4/(‖z‖*t) * ‖force r e a z c U‖ ≤ 144 * K.C * B / c 1 * ‖density z c U‖ := by
  have hc := J.valid.one
  have hk := K.pos
  have hz' : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have h₁ := uniform K J r a z (mul_nonneg ht.le hb) hs h
  have h₂ : ‖z‖+2 ≤ 3*‖z‖ := by linarith
  have h₃ : c 1/2 * ‖force r e a z c U‖ ≤
      6 * (3*‖z‖ * K.C * (t*B)) * ‖density z c U‖ := h₁.trans (by gcongr)
  field_simp
  linarith only [h₃]

end ChargeLimit.Force
