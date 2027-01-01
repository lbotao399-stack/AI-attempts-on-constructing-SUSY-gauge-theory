import ChargeLimit.ModeProbe

/-! Plane tests normalized at the insertion site in one input spin and color. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

lemma Anti.nonzero (h : Anti N z) (i : Fin 4) : z i ≠ 0 := by
  intro he
  have ha := h i
  rw [he,zero_pow N.pos.ne'] at ha
  simp at ha

lemma Anti.wave_ne (h : Anti N z) (cut x : Lattice N) : wave cut z x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h.nonzero i)

def test (z : Phase) (x : Lattice N) (a : Fin 3) (b : Fin 4) :=
  plane (opposite N) z (fun d s => if d = a ∧ s = b then (wave (opposite N) z x)⁻¹ else 0)

theorem Anti.normalized (h : Anti N z) (x : Lattice N) (a d : Fin 3) (b s : Fin 4) :
    test z x a b (x,s,d) = if d = a ∧ s = b then 1 else 0 := by
  simp [test,plane,mul_ite,h.wave_ne]

theorem Anti.at_site (h : Anti N z) (x : Lattice N) (a d : Fin 3) (b s : Fin 4) :
    (Center.operator 1 *ᵥ test z x a b) (x,s,d) =
      if d = a then (1/2:ℂ) * symbol z s b else 0 := by
  have hj : Joint (opposite N) z (test z x a b) := h.joint _ _
  have he := congrFun hj.action (x,s,d)
  rw [Pi.smul_apply,Complex.real_smul,Complex.ofReal_ofNat,on_spin] at he
  simp only [h.normalized,ite_and,mul_ite,mul_one,mul_zero] at he
  rw [operator_flat]
  by_cases hd : d = a
  · simp [hd] at he ⊢
    linear_combination he/2
  simp [hd] at he ⊢
  exact he

end ChargeLimit.Dispersion
