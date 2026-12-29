import CommonRing.ThinDensity

/-! Bilocal readings at fixed scale, fixed external word and fixed direction.
The natural numbers index the moment and the number of derivatives on the centre test. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : CurlLine V} (F : ThinDensity A)

structure ThinRead (V : Type) [AddCommGroup V] [Module ℂ V] where
  dχ : ℕ → ℕ → Fin 2 → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  pχ : ℕ → ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  θ' : ℕ → ℕ → Fin 2 → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  dpχ : ℕ → ℕ → Fin 2 → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  ddχ : ℕ → ℕ → Fin 2 → Fin 2 → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  variedD : ℕ → ℕ → Fin 2 → V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  variedP : ℕ → ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ

variable (r : ThinRead V)

structure ThinIBP : Prop where
  y : ∀ (m : ℕ) k i x y, (m+1:ℂ) * r.dχ m k i x y =
    r.dχ (m+1) (k+1) i x y + r.dχ (m+1) k i x (F.p y) + r.θ' (m+1) k i x y
  centre : ∀ m k i x y, r.θ' m k i x y = -r.dpχ m k i x y
  xp : ∀ m k i x y, r.pχ m k (F.d i x) y = -r.dpχ m k i x y
  xd : ∀ m k i j x y, r.dχ m k i (F.d j x) y = -r.ddχ m k j i x y
  symmetric : ∀ m k x y, r.ddχ m k 0 1 x y = r.ddχ m k 1 0 x y
  odd : ∀ m k i j, r.variedD m k i (F.Q j A.B) F.a =
    -r.dχ m k i (A.bar 1 (F.Q j A.B)) F.a + r.dχ m k i (F.Q j A.B) (A.bar 1 F.a)
  even : ∀ m k, r.variedP m k (F.Q 0 (F.Q 1 A.B)) F.φ =
    -r.pχ m k (A.bar 1 (F.Q 0 (F.Q 1 A.B))) F.φ - r.pχ m k (F.Q 0 (F.Q 1 A.B)) (A.bar 1 F.φ)

def ThinRead.moment (m k : ℕ) :=
  r.dχ m k 0 (F.Q 1 A.B) F.φ - r.dχ m k 1 (F.Q 0 A.B) F.φ

def ThinRead.varied (m k : ℕ) :=
  -(r.variedD m k 0 (F.Q 1 A.B) F.a - r.variedD m k 1 (F.Q 0 A.B) F.a) +
    F.c⁻¹ * r.variedP m k (F.Q 0 (F.Q 1 A.B)) F.φ

variable {F r} (h : ThinIBP F r)
include h

theorem ThinIBP.odd_part (closed : A.bar 1 A.B = 0) (m k : ℕ) :
    r.variedD m k 0 (F.Q 1 A.B) F.a - r.variedD m k 1 (F.Q 0 A.B) F.a =
      r.dχ m k 0 (F.Q 1 A.B) (F.p F.φ) - r.dχ m k 1 (F.Q 0 A.B) (F.p F.φ) := by
  simp only [h.odd,F.first closed,F.descent,map_smul,LinearMap.smul_apply,
    h.xd,h.symmetric,smul_eq_mul]
  ring

theorem ThinIBP.even_part (closed : A.bar 1 A.B = 0) (m k : ℕ) :
    F.c⁻¹ * r.variedP m k (F.Q 0 (F.Q 1 A.B)) F.φ =
      -(r.θ' m k 0 (F.Q 1 A.B) F.φ - r.θ' m k 1 (F.Q 0 A.B) F.φ) := by
  simp only [h.even,F.second closed,F.chiral,map_zero,sub_zero,map_smul,map_sub,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h.xp,h.centre]
  rw [mul_neg,inv_mul_cancel_left₀ F.nonzero]

theorem ThinIBP.recurrence (closed : A.bar 1 A.B = 0) (m k : ℕ) :
    (m+1:ℂ) * r.moment F m k = r.moment F (m+1) (k+1) - r.varied F (m+1) k := by
  unfold ThinRead.moment ThinRead.varied
  rw [mul_sub,h.y,h.y,h.odd_part closed,h.even_part closed]
  ring

#print axioms XuGap.NativeSchwartz.ThinRead
#print axioms XuGap.NativeSchwartz.ThinIBP
#print axioms XuGap.NativeSchwartz.ThinRead.moment
#print axioms XuGap.NativeSchwartz.ThinRead.varied
#print axioms XuGap.NativeSchwartz.ThinIBP.odd_part
#print axioms XuGap.NativeSchwartz.ThinIBP.even_part
#print axioms XuGap.NativeSchwartz.ThinIBP.recurrence
end XuGap.NativeSchwartz
