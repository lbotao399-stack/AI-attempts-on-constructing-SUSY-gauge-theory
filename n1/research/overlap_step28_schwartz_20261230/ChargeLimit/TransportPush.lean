import ChargeLimit.TransportFamily

/-! The actual transported array and its unique splitting. Leakage is measured after transport and before the section is subtracted. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

namespace Tower

variable (T)

def push (N s : ℕ) : E N →ₗ[ℂ] E s :=
  if h : s ≤ N then
    Nat.decreasingInduction (motive := fun s _ => E N →ₗ[ℂ] E s)
      (fun k _ F => (T.step k).comp F) LinearMap.id h
  else 0

lemma push_top (N : ℕ) (x : E N) : T.push N N x = x := by
  rw [push,dif_pos le_rfl,Nat.decreasingInduction_self]
  rfl

lemma push_step (h : s < N) (x : E N) :
    T.push N s x = T.step s (T.push N (s+1) x) := by
  rw [push,dif_pos h.le,Nat.decreasingInduction_succ_left _ _ (show s+1 ≤ N from h),push,
    dif_pos (show s+1 ≤ N from h)]
  rfl

def coord (N s : ℕ) : E N →ₗ[ℂ] Read := (T.read s).comp (T.push N s)

def Q (N s : ℕ) : E N →ₗ[ℂ] E s :=
  T.push N s - (T.lift N s).comp (T.coord N s)

def z (N s : ℕ) : E N →ₗ[ℂ] Read :=
  (T.read s).comp ((T.step s).comp (T.Q N (s+1)))

lemma split (N s : ℕ) (x : E N) :
    T.push N s x = T.lift N s (T.coord N s x) + T.Q N s x := by
  simp only [Q,LinearMap.sub_apply,LinearMap.comp_apply,add_sub_cancel]

lemma coord_top (N : ℕ) (x : E N) : T.coord N N x = T.read N x := by
  simp only [coord,LinearMap.comp_apply,push_top]

lemma Q_top (N : ℕ) (x : E N) :
    T.Q N N x = x - T.raw N (T.read N x) := by
  simp only [Q,LinearMap.sub_apply,LinearMap.comp_apply,push_top,lift_top,coord_top]

end Tower

end ChargeLimit.Transport
