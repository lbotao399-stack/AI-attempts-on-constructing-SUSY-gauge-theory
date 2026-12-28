import XuGap.PointMultiplet
import Mathlib.LinearAlgebra.Quotient.Basic
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H V τ:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D:Submodule ℂ H} {S:Superalgebra D} [AddCommGroup V] [Module ℂ V]
/-- The actual sector's original test maps before deleting labels that are null in that sector.
All identities and FZ normalization are on those literal maps. -/
structure ActualRawPointMultiplet (S:Superalgebra D) (V τ:Type*) [AddCommGroup V] [Module ℂ V] where
  fz : τ → FZ S
  cX : ℂ
  common : ∀ f, (fz f).cX = cX
  smear : τ → Bool → V →ₗ[ℂ] Module.End ℂ D
  Q : Fin 2 → Module.End ℂ V
  bar : Fin 2 → Module.End ℂ V
  deriv : Fin 2 → Fin 2 → Module.End ℂ V
  hQ : ∀ f t i v, smear f t (Q i v) = S.undotted i (!t) (smear f (!t) v)
  hbar : ∀ f t i v, smear f t (bar i v) = S.dotted i (!t) (smear f (!t) v)
  hd : ∀ f t i k v, smear f t (deriv i k v) = S.deriv i k (smear f t v)
  J : Fin 2 → Fin 2 → V
  X : V
  Xstar : V
  Bstar : V
  hJ : ∀ f t i k, smear f t (J i k) = if t then 0 else (fz f).J i k
  hX : ∀ f t, smear f t X =
    if t then 0 else anomaly (fz f).cX (fz f).offset (fz f).scalar
  hStar : ∀ f t, smear f t Xstar =
    if t then 0 else anomaly (conj (fz f).cX) (conj (fz f).offset) (fz f).scalarStar
  hEven : ∀ f, smear f true Bstar = 0
  curl : ∀ f, (fz f).curl = S.dotted 1 false (smear f false Bstar)
variable (A:ActualRawPointMultiplet S V τ)
def ActualRawPointMultiplet.joint : V →ₗ[ℂ] (τ → Bool → Module.End ℂ D) :=
  LinearMap.pi fun f => LinearMap.pi (A.smear f)
def ActualRawPointMultiplet.null : Submodule ℂ V := LinearMap.ker A.joint
theorem ActualRawPointMultiplet.mem_null (v:V) : v ∈ A.null ↔ ∀ f p, A.smear f p v=0 := by
  rw [ActualRawPointMultiplet.null,LinearMap.mem_ker]
  constructor
  · intro h f p
    exact congrFun (congrFun h f) p
  · intro h
    funext f p
    exact h f p
theorem ActualRawPointMultiplet.null_Q (i:Fin 2) :
    A.null ≤ A.null.comap (A.Q i) := by
  intro v hv
  apply (A.mem_null _).mpr
  intro f p
  rw [A.hQ,(A.mem_null v).mp hv f (!p),map_zero]
theorem ActualRawPointMultiplet.null_bar (i:Fin 2) :
    A.null ≤ A.null.comap (A.bar i) := by
  intro v hv
  apply (A.mem_null _).mpr
  intro f p
  rw [A.hbar,(A.mem_null v).mp hv f (!p),map_zero]
theorem ActualRawPointMultiplet.null_deriv (i k:Fin 2) :
    A.null ≤ A.null.comap (A.deriv i k) := by
  intro v hv
  apply (A.mem_null _).mpr
  intro f p
  rw [A.hd,(A.mem_null v).mp hv f p,map_zero]
def ActualRawPointMultiplet.quotientSmear (f:τ) (p:Bool) : (V ⧸ A.null) →ₗ[ℂ] Module.End ℂ D :=
  A.null.liftQ (A.smear f p) (fun v hv => (A.mem_null v).mp hv f p)
@[simp] theorem ActualRawPointMultiplet.quotientSmear_mk (f:τ) (p:Bool) (v:V) :
    A.quotientSmear f p (A.null.mkQ v) = A.smear f p v := rfl
theorem ActualRawPointMultiplet.quotient_detects {u v:V ⧸ A.null}
    (h:∀ f p,A.quotientSmear f p u = A.quotientSmear f p v) : u=v := by
  have hj : A.null.liftQ A.joint (le_rfl) u = A.null.liftQ A.joint (le_rfl) v := by
    funext f p
    have he (w:V ⧸ A.null) : A.null.liftQ A.joint (le_rfl) w f p = A.quotientSmear f p w := by
      induction w using Submodule.Quotient.induction_on with
      | _ x => rfl
    simpa only [he] using h f p
  exact (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' A.null A.joint (rfl : A.null=LinearMap.ker A.joint))) hj
/-- Same physical smears and source identities, now on the common faithful sector quotient.
No q-exactness is inferred from new sector kernel vectors. -/
def ActualRawPointMultiplet.faithful : PointMultiplet S (V ⧸ A.null) τ where
  fz := A.fz
  cX := A.cX
  common := A.common
  smear := A.quotientSmear
  detects := A.quotient_detects
  Q i := A.null.mapQ A.null (A.Q i) (A.null_Q i)
  bar i := A.null.mapQ A.null (A.bar i) (A.null_bar i)
  deriv i k := A.null.mapQ A.null (A.deriv i k) (A.null_deriv i k)
  hQ f p i v := by
    induction v using Submodule.Quotient.induction_on with
    | _ x => exact A.hQ f p i x
  hbar f p i v := by
    induction v using Submodule.Quotient.induction_on with
    | _ x => exact A.hbar f p i x
  hd f p i k v := by
    induction v using Submodule.Quotient.induction_on with
    | _ x => exact A.hd f p i k x
  J i k := A.null.mkQ (A.J i k)
  X := A.null.mkQ A.X
  Xstar := A.null.mkQ A.Xstar
  Bstar := A.null.mkQ A.Bstar
  hJ := A.hJ
  hX := A.hX
  hStar := A.hStar
  hEven := A.hEven
  curl := A.curl
#print axioms XuGap.ActualRawPointMultiplet.mem_null
#print axioms XuGap.ActualRawPointMultiplet.null_Q
#print axioms XuGap.ActualRawPointMultiplet.null_bar
#print axioms XuGap.ActualRawPointMultiplet.null_deriv
#print axioms XuGap.ActualRawPointMultiplet.quotientSmear_mk
#print axioms XuGap.ActualRawPointMultiplet.quotient_detects
#print axioms XuGap.ActualRawPointMultiplet.faithful
end XuGap
