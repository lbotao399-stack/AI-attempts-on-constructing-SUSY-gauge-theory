import GoT.Compat
import GoT.Lib.Curl
import GoT.Lib.Point

/-!
# Fields as bounded operators on energy bands, and the hook tensor

Shared terms for the bridge from `SYM` to `XuGap.gap_of_resolutions`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT

namespace PoincareRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

/-- The projection onto the band `[0, E]`, on the whole Hilbert space. -/
def cut (E : ℝ) : H →L[ℂ] H := (U.low E).starProjection

/-- `U(x)` as a bounded operator. -/
def tr (x : E4) : H →L[ℂ] H := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap

/-- `A` is the energy `H 1_{[0,d]}(H)`. -/
def IsHP (d : ℝ) (A : H →L[ℂ] H) : Prop :=
  A = A.comp (U.cut d) ∧ ∀ v : U.smooth, (v : H) ∈ U.low d → A v = U.P 0 v
end PoincareRep

namespace Theory
variable (T : Theory)

/-- `X` is the point field `φ_V(0)` between two vectors of energy at most `E`. -/
def IsBlock (E : ℝ) (V : T.L) (X : T.H →L[ℂ] T.H) : Prop :=
  X = (T.U.cut E).comp (X.comp (T.U.cut E)) ∧
  ∀ (h : Test) (v w : T.U.smooth), (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ =
      ∫ x, h x * ⟪T.U.trans (-x) w, X (T.U.trans (-x) v)⟫_ℂ

open Classical in
def block (E : ℝ) (V : T.L) : T.H →L[ℂ] T.H :=
  if h : ∃ X, T.IsBlock E V X then h.choose else 0

/-- The hook tensor: the space rotations of `δ curl` and `δ̄ curlOpp`. -/
def hook : Submodule ℂ T.L := Submodule.span ℂ {W | ∃ (A A' : SL2) (α : Fin 2),
  A.1 ∈ unitary M2 ∧ A'.1 = A.1.map conj ∧
    (W = T.rot (A, A') (T.δ α T.curl) ∨ W = T.rot (A, A') (T.δb α T.curlOpp))}

/-- Real derivatives `∂_i`, the raised tensor `T^{jk}`, and `F^{ij} = ε^{ijmn} ∂_m R_n`. -/
def low (i : Fin 4) : Module.End ℂ T.L := (if i = 0 then -I else 1 : ℂ) • T.der i
def up (j k : Fin 4) : T.L :=
  (if j = 0 ∧ k = 0 then -1 else if j = 0 ∨ k = 0 then I else 1 : ℂ) • T.Θ j k
def dualR (i j : Fin 4) : T.L :=
  ∑ m, ∑ n, lc i j m n • T.low m ((if n = 0 then -I else 1 : ℂ) • T.R n)

def grad {ι : Type} (V : ι → T.L) (j : ι × Fin 4) (E : ℝ) : T.H →L[ℂ] T.H :=
  (if j.2 = 0 then -I else 1 : ℂ) • T.block E (T.der j.2 (V j.1))

def HookFrame {n : ℕ} (V : Fin (n + 1) → T.L) : Prop := Submodule.span ℂ (Set.range V) = T.hook

/-- [MG Sector (4), first half] -/
def HookSmall : Prop := ∀ W ∈ T.hook, ∀ δ > 0, ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ →
  ‖T.block E W‖ ≤ δ * E ^ 5

/-- [MG Sector (4), second half] -/
def HookShell : Prop := ∀ W ∈ T.hook, ∀ h : Test, (∀ p, 2 ≤ ‖p‖ → PoincareRep.symbol h p = 0) →
  ∃ C : ℝ, ∃ E₀ > 0, ∀ t E : ℝ, 0 < t → t ≤ E → E ≤ E₀ → ∀ h' : Test,
    (∀ x, h' x = (t : ℂ) ^ 4 * h (t • x)) → ∀ v w : T.U.smooth,
    (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      ‖⟪(w : T.H), (T.field W h' v : T.H)⟫_ℂ‖ ≤
        C * E ^ (7 / 2 : ℝ) * t ^ (3 / 2 : ℝ) * ‖(v : T.H)‖ * ‖(w : T.H)‖
end Theory

/-- Test coefficients with the symmetry of the hook, metric `(+,-,-,-)`. Same as upstream's `IsHook`. -/
def HookShape (f : Fin 4 → Fin 4 → Fin 4 → ℂ) : Prop :=
  (∀ i j k, f i j k = -f j i k) ∧ (∀ i j k, f i j k + f j k i + f k i j = 0) ∧
    ∀ j, ∑ i, (if i = 0 then 1 else -1 : ℂ) * f i j i = 0

end GoT
