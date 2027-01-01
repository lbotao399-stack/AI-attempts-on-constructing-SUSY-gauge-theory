import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exact original OA Vacuum energy zero Lemma1(3) finite backward
winding recurrence. Numerical per-step source is external. -/
noncomputable section
namespace B7ActualOldWinding

theorem winding_local_absorb (ν ν' A C B c r e' : ℝ)
    (hν:0≤ν)(hν':r*ν≤ν')(hA:0≤A)(hC:0≤C)(hB:0≤B)
    (hc:0<c)(hr:1<r)
    (hsmall:A*Real.exp (-c*(r-1)*ν)≤1/2)
    (hCB:2*C≤B)(he':e'≤B*Real.exp (-c*ν')):
    A*e'+C*Real.exp (-(2*c)*ν)≤B*Real.exp (-c*ν) := by
  have hE:Real.exp (-c*ν')≤Real.exp (-c*(r-1)*ν)*Real.exp (-c*ν):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE2:Real.exp (-(2*c)*ν)≤Real.exp (-c*ν):=by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    A*e'+C*Real.exp (-(2*c)*ν)
      ≤ A*(B*Real.exp (-c*ν'))+C*Real.exp (-c*ν):=
        add_le_add (mul_le_mul_of_nonneg_left he' hA) (mul_le_mul_of_nonneg_left hE2 hC)
    _ ≤ A*(B*(Real.exp (-c*(r-1)*ν)*Real.exp (-c*ν)))+C*Real.exp (-c*ν):=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hB) hA) (le_refl _)
    _ = (A*Real.exp (-c*(r-1)*ν))*B*Real.exp (-c*ν)+C*Real.exp (-c*ν):=by ring
    _ ≤ (1/2)*B*Real.exp (-c*ν)+(B/2)*Real.exp (-c*ν):=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hB) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    _ = B*Real.exp (-c*ν):=by ring

theorem actual_backward_winding (N:ℕ)(ν e:ℕ→ℝ)(A C B c r:ℝ)
    (hν:∀s,0≤ν s)(hGrow:∀s,r*ν s≤ν (s+1))
    (hA:0≤A)(hC:0≤C)(hB:0≤B)(hc:0<c)(hr:1<r)
    (hSmall:∀s,A*Real.exp (-c*(r-1)*ν s)≤1/2)(hCB:2*C≤B)
    (hTop:e N≤B*Real.exp (-c*ν N))
    (hStep:∀s<N,e s≤A*e (s+1)+C*Real.exp (-(2*c)*ν s)):
    ∀s≤N,e s≤B*Real.exp (-c*ν s) := by
  have h:∀k≤N,e (N-k)≤B*Real.exp (-c*ν (N-k)):=by
    intro k
    induction k with
    | zero=>intro _;simpa using hTop
    | succ k ih=>
      intro hk
      have z:N-(k+1)+1=N-k:=by omega
      have hs:N-(k+1)<N:=by omega
      apply (hStep _ hs).trans
      apply winding_local_absorb _ _ A C B c r _ (hν _) (hGrow _) hA hC hB hc hr
        (hSmall _) hCB
      rw [z]
      exact ih (by omega)
  intro s hs
  have z:N-(N-s)=s:=by omega
  simpa only [z] using h (N-s) (by omega)

end B7ActualOldWinding
