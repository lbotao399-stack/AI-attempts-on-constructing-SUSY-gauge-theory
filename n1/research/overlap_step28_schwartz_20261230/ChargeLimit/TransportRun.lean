import ChargeLimit.TransportFit

/-! A cutoff can have its own length, level spaces, couplings and error budget. The input predicate refers only to the bare data. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

structure Run where
  n : ℕ
  E : ℕ → Type
  [group : ∀ s, NormedAddCommGroup (E s)]
  [space : ∀ s, NormedSpace ℂ (E s)]
  T : Tower E
  p : Prices
  x : E (n+1)
  y : E (n+1)
  ε : ℝ

attribute [instance] Run.group Run.space

namespace Run

variable (a : Run)

def Valid := Estimates a.T a.p (a.n+1) ∧ Raw a.T a.p a.x a.y a.ε

def scale := a.p.L a.n
def error := allowance a.scale + a.ε

def u := a.T.w (a.n+1) a.x
def v := a.T.w (a.n+1) a.y

def q := quotient a.u a.v
def w := mix a.u a.v
def normalized := fit a.u a.v

def equation := a.x - a.q • a.y
def breaking := a.T.remove (a.n+1) a.equation

lemma reading : a.T.w (a.n+1) a.equation = a.w := by
  rw [equation,map_sub,map_smul]
  rfl

lemma breaking_eq :
    a.breaking = a.equation - a.T.raw (a.n+1) a.w := by
  rw [breaking,Tower.remove,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    reading]

lemma normalized_breaking :
    (k a.q:ℂ) • a.breaking =
      ((k a.q:ℂ) • a.x + m a.q • a.y) - a.T.raw (a.n+1) a.normalized := by
  rw [breaking_eq,normalized,fit_eq,map_smul,smul_sub,equation,smul_sub,smul_smul,
    m,neg_mul,neg_smul,← sub_eq_add_neg]
  rfl

variable {a}

lemma Valid.close (h : a.Valid) (hs : a.error ≤ 1/10) :
    Close a.u a.v a.error := h.2.close h.1 hs

theorem Valid.current (h : a.Valid) (hs : a.error ≤ 1/10) :
    ‖a.q - 1‖ + ‖primary a.w - 1‖ + ‖secondary a.w‖ ≤
      a.scale ^ (-(9/10:ℝ)) + 13 * a.ε := h.2.current h.1 hs

theorem Valid.physical (h : a.Valid) (hs : a.error ≤ 1/10)
    {N : ℕ+} (f : Paper.Lattice N → ℂ) (d J K : FieldTable N) (b : ℂ) :
    columns a.normalized f d J K b =
      primary a.normalized * transfer f J + secondary a.normalized * transfer f K +
      errorTerm a.normalized f d J K :=
  Channel.physical _ (h.close hs).fit_last _ _ _ _ _

end Run

end ChargeLimit.Transport
