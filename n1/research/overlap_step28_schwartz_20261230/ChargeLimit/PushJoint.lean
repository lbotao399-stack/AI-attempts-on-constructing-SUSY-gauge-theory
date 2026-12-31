import ChargeLimit.PushCarries

/-! Conditional exterior products with a joint scalar mark. A factor
depending only on the coarse field can then be taken out on the right. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

theorem both (ho : Tame O) (ha : Tame A) (cut : Lattice N) (w : Weight N) :
    Carries cut w O A (fun V => G cut V * W w (fun U => O U * A U) V) :=
  ⟨raw_tame cut w (ho.mul ha), joint cut w (ho.mul ha)⟩

theorem scalar (ho : Tame O) {f : GaugeField (N*2) → ℂ} (hf : Tame f)
    (cut : Lattice N) (w : Weight N) :
    Carries cut w O (fun U => f U • (1:Grassmann N))
      (fun V => G cut V * W w (fun U => f U • O U) V) := by
  have p := both ho ((tame_const (1:Grassmann N)).smul (tame_scalar hf).1 (tame_scalar hf).2) cut w
  simpa only [mul_smul_comm,mul_one] using p

theorem Carries.append (h : Carries cut w O A R) (Z : Coarse N) (hb : Tame B)
    (hk : ∀ U, w.density U ≠ 0 → B U = Z (fermionLinks U)) :
    Carries cut w O (fun U => A U * Z (fermionLinks U)) (fun V => R V * Z V) := by
  have ht : Tame (raw cut w (fun U => O U * (A U * Z (fermionLinks U)))) := by
    have k : raw cut w (fun U => O U * (A U * Z (fermionLinks U))) =
        fun U => raw cut w (fun U => O U * A U) U * B U := by
      funext U
      by_cases hu : w.density U = 0
      · simp [raw,weight,hu]
      simp only [hk U hu,raw,weight,smul_mul_assoc,mul_assoc]
    rw [k]
    exact h.tame.mul hb
  refine ⟨ht,fun V => ?_⟩
  rw [← h.value]
  refine pull h.tame ht V (LinearMap.mulRight ℂ (Z V)) fun U hu => ?_
  simp only [hu,raw,weight,LinearMap.mulRight_apply,smul_mul_assoc,mul_assoc]

end ChargeLimit.Push
