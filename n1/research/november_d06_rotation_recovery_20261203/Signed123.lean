import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Finite endpoint/word identities; physical analysis and conditional Haar domination are in the note. -/
namespace Signed123
theorem earlier_pair_cancel {R : Type*} [Ring R] (M A : R) :
    -(M*A)+M*A=0 := neg_add_cancel _
theorem later_pair_cancel {R : Type*} [Ring R] (M A : R) :
    M*A-M*A=0 := sub_self _
theorem two_boundary {R : Type*} [Ring R] (T S F : R) :
    (1-T)*(1-S)*F=F-T*F-S*F+T*S*F := by noncomm_ring

/-- Actual mixed boundary algebra once both singleton-label faces annihilate the input. -/
theorem endpoint_commutator {R : Type*} [Ring R] (A B M G : R)
    (ha : M * (A * G) = 0) (hb : M * (B * G) = 0)
    (hab : M * (B * (A * G)) = 0) :
    (A * (B*M-M*B) - (B*M-M*B) * A)*G = A*(B*(M*G)) := by
  calc
    _ = A*(B*(M*G)) - A*(M*(B*G)) - B*(M*(A*G)) + M*(B*(A*G)) := by noncomm_ring
    _ = _ := by simp [ha, hb, hab]

def kap (s : ℚ) := s/(1+5*s^2)
def normB (s : ℚ) := (1+5*s^2)/(1-s^2)

theorem walk_budget (s : ℚ) (hs : 0<s) : kap s/s+5*(kap s*s)=1 := by
  unfold kap; field_simp
theorem root_budget (s : ℚ) (hs : 0<s) (ht : s<1) : normB s*(1-6*kap s*s)=1 := by
  have h2 : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1+s by linarith)]
  unfold normB kap; field_simp; ring
theorem signed_dipole (s w u v : ℚ) (h : s ≠ 0) :
    w*s*(kap s/s)*u - w*(kap s*s)*v = w*(kap s)*(u-s*v) := by
  field_simp
theorem mixed_boundary {p : Type*} [Fintype p] (w : p→ℚ) (f g : p→ℚ)
    (h : ∀ i, f i=g i) : (∑ i, w i*(f i-g i))=0 := by simp [h]

def dot3 (u v : Fin 3 → ℝ) := ∑ i, u i * v i
def proj (u : Fin 3 → ℝ) (i j : Fin 3) := (if i=j then (1:ℝ) else 0)-u i*u j

theorem two_planes (u v : Fin 3 → ℝ) :
    (∑ i, ∑ j, proj u i j * proj v j i) =
    3-dot3 u u-dot3 v v+(dot3 u v)^2 := by
  simp [proj, dot3, Fin.sum_univ_succ]
  ring

theorem unit_plane_floor (u v : Fin 3 → ℝ) (hu : dot3 u u=1) (hv : dot3 v v=1) :
    1 ≤ ∑ i, ∑ j, proj u i j * proj v j i := by
  rw [two_planes,hu,hv]; nlinarith [sq_nonneg (dot3 u v)]

theorem cayley_half (c a b : ℝ) (hc : c≤1) (ha : 0≤a) (hb : 0≤b) :
    c-2*a ≤ (c*(1-a)+2*b)/(1+a) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg ha (sub_nonneg.mpr hc), sq_nonneg a]

theorem two_tail_cost (e : ℝ) (h : 0≤e) (h' : e≤1) : 2*e+e^2 ≤ 3*e := by
  nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

#print axioms earlier_pair_cancel
#print axioms later_pair_cancel
#print axioms endpoint_commutator
#print axioms two_boundary
#print axioms walk_budget
#print axioms root_budget
#print axioms signed_dipole
#print axioms mixed_boundary
#print axioms two_planes
#print axioms unit_plane_floor
#print axioms cayley_half
#print axioms two_tail_cost
end Signed123
