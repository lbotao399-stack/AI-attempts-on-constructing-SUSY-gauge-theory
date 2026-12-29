import CommonRing.CurlLine

/-! Curl §3. The two undotted components use the same unphased dotted charge as the highest line.
The index of the chosen holomorphic derivative is fixed throughout the shell calculation. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : CurlLine V)

def CurlLine.B := A.bar 0 A.χ

structure ThinDensity where
  Q : Fin 2 → Module.End ℂ V
  d : Fin 2 → Module.End ℂ V
  p : Module.End ℂ V
  φ : V
  a : V
  c : ℂ
  nonzero : c ≠ 0
  chiral : A.bar 1 φ = 0
  descent : A.bar 1 a = p φ
  mixed : ∀ i x, A.bar 1 (Q i x) + Q i (A.bar 1 x) = c • d i x
  commute : ∀ x, Q 0 (d 1 x) = d 1 (Q 0 x)

variable {A} (F : ThinDensity A)

theorem ThinDensity.first (closed : A.bar 1 A.B = 0) (i : Fin 2) :
    A.bar 1 (F.Q i A.B) = F.c • F.d i A.B := by
  simpa only [closed,map_zero,add_zero] using F.mixed i A.B

theorem ThinDensity.second (closed : A.bar 1 A.B = 0) :
    A.bar 1 (F.Q 0 (F.Q 1 A.B)) =
      F.c • (F.d 0 (F.Q 1 A.B) - F.d 1 (F.Q 0 A.B)) := by
  have h := F.mixed 0 (F.Q 1 A.B)
  rw [F.first closed,map_smul,F.commute] at h
  rw [smul_sub,eq_sub_iff_add_eq]
  exact h

#print axioms XuGap.NativeSchwartz.CurlLine.B
#print axioms XuGap.NativeSchwartz.ThinDensity
#print axioms XuGap.NativeSchwartz.ThinDensity.first
#print axioms XuGap.NativeSchwartz.ThinDensity.second
end XuGap.NativeSchwartz
