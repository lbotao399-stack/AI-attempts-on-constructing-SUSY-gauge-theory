import GoT.Proof.StressPairs
import GoT.Stmt.LabelAlgebra

/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (port of `ward_gap/StressMatch.lean`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT.StressMatch

open Theory StressPairs

abbrev Slot := Fin 2 × Fin 2

section upstream

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def pauliRead (μ : Fin 4) (v : Slot → V) : V :=
  if μ = 0 then (1/2:ℂ) • (v (0,0) + v (1,1))
  else if μ = 1 then (1/2:ℂ) • (v (0,1) + v (1,0))
  else if μ = 2 then (Complex.I/2) • (v (0,1) - v (1,0))
  else (1/2:ℂ) • (v (0,0) - v (1,1))

def readTwo (B : Slot → Slot → V) (μ ν : Fin 4) := pauliRead μ (fun x => pauliRead ν (B x))

def hookSign (i : Fin 4) : ℝ := if i = 0 then 1 else -1

variable (Q bar : Fin 2 → Module.End ℂ V) (deriv : Fin 2 → Fin 2 → Module.End ℂ V) (J : Fin 2 → Fin 2 → V)

def currentPair (x y : Slot) : V := Q y.1 (bar y.2 (J x.1 x.2)) - deriv y.1 y.2 (J x.1 x.2)

def currentStress (κ : ℝ) : Slot → Slot → V := fun x y =>
  (2 * Complex.I * (κ:ℂ))⁻¹ • (currentPair Q bar deriv J x y + currentPair Q bar deriv J y x)

def traceCorrection (U : Slot → Slot → V) : V :=
  -(U (0,0) (1,1) - U (0,1) (1,0) - U (1,0) (0,1) + U (1,1) (0,0))

def fzStress (κ : ℝ) : Slot → Slot → V := fun x y => currentStress Q bar deriv J κ x y +
  (eps x.1 y.1 * eps x.2 y.2) • traceCorrection (currentStress Q bar deriv J κ)

end upstream

variable {T : Theory}

/-- `[δ̄, δ] R`. -/
def comm (T : Theory) (α α' β β' : Fin 2) : T.L :=
  T.δb α' (T.δ α (T.bi T.R β β')) - T.δ α (T.δb α' (T.bi T.R β β'))

/-- Real-time stress tensor `T^{jk}`: `-Θ₄₄`, `i Θ₄ₖ`, `Θⱼₖ`. -/
def real (T : Theory) (j k : Fin 4) : T.L :=
  (if j = 0 then (if k = 0 then -1 else I) else (if k = 0 then I else 1) : ℂ) • T.Θ j k

theorem real_density (h : Core T) (k) : real T k 0 = T.momentumDensity k := by
  unfold real momentumDensity
  rw [h.Θ_symm]
  fin_cases k <;> simp

theorem lam_var (LA : Stmt.LabelAlgebra) (h : Core T) (α β) :
    T.δ α (T.lam β) = (eps α β / 2) • T.F ∧ T.δb α (T.lamb β) = (epsd α β / 2) • T.Fb := by
  obtain ⟨dd, bb⟩ : (∀ α β V, T.δ α (T.δ β V) = -T.δ β (T.δ α V)) ∧
      ∀ α β V, T.δb α (T.δb β V) = -T.δb β (T.δb α V) :=
    ⟨fun α β V => eq_neg_of_add_eq_zero_left ((LA T h).2.2.2.1 α β V),
      fun α β V => eq_neg_of_add_eq_zero_left ((LA T h).2.2.2.2.1 α β V)⟩
  have z {V : T.L} (e : V = -V) : V = 0 := by
    have : (2 : ℂ) • V = 0 := by rw [two_smul]; nth_rw 2 [e]; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have a := dd 0 0 T.φ; have b := dd 1 1 T.φ; have c := dd 1 0 T.φ
  have a' := bb 0 0 T.φb; have b' := bb 1 1 T.φb; have c' := bb 1 0 T.φb
  constructor <;> fin_cases α <;> fin_cases β <;>
    simp [eps, epsd, F, Fb, lam, lamb, z a, z b, z a', z b', c, c', smul_smul]

/-- `XuGap` data from `SYM`: `p` is the descent phase, `n = √(2/a)`, `c` the scale of the current. -/
def Q (T : Theory) (p n : ℂ) (i : Fin 2) : Module.End ℂ T.L := (p * n) • ∑ j, eps i j • T.δb j

def bar (T : Theory) (p n : ℂ) (i : Fin 2) : Module.End ℂ T.L := (-(p * n)) • ∑ j, eps i j • T.δ j

def deriv (T : Theory) (p n : ℂ) (i j : Fin 2) : Module.End ℂ T.L :=
  (1 / 2 : ℂ) • (Q T p n i * bar T p n j + bar T p n j * Q T p n i)

def J (T : Theory) (c : ℝ) (i j : Fin 2) : T.L :=
  (c : ℂ) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.R β β'

/-- The bracket of `comm_eq`. -/
def body (T : Theory) (α α' β β' : Fin 2) : T.L :=
  (2 : ℂ) • ∑ μ, ∑ ν, (tm μ β β' * tm ν α α') • (T.Θ μ ν + (1 / 4 : ℂ) • T.C3 μ ν) +
    (4 / 3 * eps α β * epsd α' β') • ∑ μ, T.Θ μ μ

end GoT.StressMatch
