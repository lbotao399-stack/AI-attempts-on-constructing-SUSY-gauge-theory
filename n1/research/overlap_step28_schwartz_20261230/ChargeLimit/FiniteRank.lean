import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-! A rank bound on the number of independent probes. It is a bound on
cardinality, not on the size of the supports, the words or the coefficients. -/
noncomputable section
open Module
namespace ChargeLimit

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

private theorem rank_descent (K : ι → Submodule ℂ E) (n : ℕ) (V : Submodule ℂ E)
    (h : finrank ℂ V ≤ n) :
    ∃ s : Finset ι, s.card ≤ n ∧ ∀ v ∈ V, (∀ i ∈ s, v ∈ K i) → ∀ i, v ∈ K i := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hV : ∀ i, V ≤ K i
    · exact ⟨∅,Nat.zero_le _,fun _ hv _ i => hV i hv⟩
    push Not at hV
    obtain ⟨i,hi⟩ := hV
    let U := V ⊓ K i
    have hU : U < V := lt_of_le_not_ge inf_le_left (fun hh => hi (hh.trans inf_le_right))
    have hlt := (Submodule.finrank_lt_finrank_of_lt hU).trans_le h
    obtain ⟨s,hs,he⟩ := ih _ hlt U le_rfl
    refine ⟨insert i s,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ hs).trans hlt)
    intro v hv hw
    exact he _ ⟨hv,hw i (Finset.mem_insert_self ..)⟩ fun j hj =>
      hw j (Finset.mem_insert_of_mem hj)

theorem finite_equations (K : ι → Submodule ℂ E) :
    ∃ s : Finset ι, s.card ≤ finrank ℂ E ∧
      ∀ v, (∀ i ∈ s, v ∈ K i) ↔ ∀ i, v ∈ K i := by
  obtain ⟨s,hs,he⟩ := rank_descent K (finrank ℂ E) ⊤ (by simp)
  exact ⟨s,hs,fun v => ⟨he v Submodule.mem_top,fun h i _ => h i⟩⟩

namespace Monomials

abbrev Space := Fin 11 → ℂ

/-- Homogenize the mixed right side with the additional, fixed input
t = 1. Its value becomes 0 in a normalized escaping direction. -/
def encode (z y w t : ℂ) : Space :=
  ![z,y,w,z*z,z*y,y*y,z*star z,z*star y,y*star z,y*star y,t]

def term (i : Fin 11) (a : ℂ) : Space →ₗ[ℂ] ℂ := a • LinearMap.proj i

/-- Three disjoint formula types (the corresponding sets of functions
can overlap at zero). Keeping the type permits a sharper rank argument. -/
inductive Shape : (ℂ → ℂ → ℂ → ℂ → ℂ) → Prop
  | first (a b c : ℂ) : Shape (fun z y w _ => z*a + y*b - w*c)
  | second (a b c : ℂ) : Shape (fun z y _ _ => z*z*a + z*y*b + y*y*c)
  | mixed (a b c d e : ℂ) : Shape (fun z y _ t =>
      z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e)

/-- A linear measurement of the lift, with one definite scaling
degree for a simultaneous real dilation of z,y,w and quadratic
dilation of the right side. -/
structure Row (P : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop where
  shape : Shape P
  linear : ∃ L : Space →ₗ[ℂ] ℂ, ∀ z y w t, P z y w t = L (encode z y w t)
  scale : ∃ d : ℕ, ∀ (r : ℝ) (z y w t : ℂ),
    P (r*z) (r*y) (r*w) ((r:ℂ)^2*t) = (r:ℂ)^d * P z y w t

lemma Row.congr {P Q : ℂ → ℂ → ℂ → ℂ → ℂ} (hp : Row P)
    (he : ∀ z y w t, Q z y w t = P z y w t) : Row Q := by
  rw [show Q = P by funext z y w t; exact he z y w t]
  exact hp

lemma first (a b c : ℂ) : Row fun z y w _ => z*a + y*b - w*c := by
  constructor
  · exact .first a b c
  · refine ⟨term 0 a + term 1 b - term 2 c,fun z y w _ => ?_⟩
    change _ = a*z + b*y - c*w
    rw [mul_comm a,mul_comm b,mul_comm c]
  · exact ⟨1,by intros; ring⟩

lemma second (a b c : ℂ) : Row fun z y _ _ => z*z*a + z*y*b + y*y*c := by
  constructor
  · exact .second a b c
  · refine ⟨term 3 a + term 4 b + term 5 c,fun z y _ _ => ?_⟩
    change _ = a*(z*z) + b*(z*y) + c*(y*y)
    rw [mul_comm a,mul_comm b,mul_comm c]
  · exact ⟨2,by intros; ring⟩

lemma mixed (a b c d e : ℂ) :
    Row fun z y _ t => z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e := by
  constructor
  · exact .mixed a b c d e
  · refine ⟨term 6 a + term 7 b + term 8 c + term 9 d - term 10 e,fun z y _ t => ?_⟩
    change _ = a*(z*star z) + b*(z*star y) + c*(y*star z) + d*(y*star y) - e*t
    rw [mul_comm a,mul_comm b,mul_comm c,mul_comm d,mul_comm e]
  · refine ⟨2,fun r z y w t => ?_⟩
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
    ring

theorem eleven {P : ι → ℂ → ℂ → ℂ → ℂ → ℂ} (h : ∀ i, Row (P i)) :
    ∃ s : Finset ι, s.card ≤ 11 ∧
      ∀ z y w t, (∀ i ∈ s, P i z y w t = 0) ↔ ∀ i, P i z y w t = 0 := by
  choose L hL using fun i => (h i).linear
  obtain ⟨s,hc,he⟩ := finite_equations (fun i => LinearMap.ker (L i))
  refine ⟨s,by simpa [Space,Module.finrank_pi] using hc,fun z y w t => ?_⟩
  simpa only [LinearMap.mem_ker,← hL] using he (encode z y w t)

end Monomials
end ChargeLimit
