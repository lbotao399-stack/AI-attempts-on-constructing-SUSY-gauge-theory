import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Original real stationary signed link word: actual unitary
unmarked link factors of norm one. Derivative bounds grow only
as powers of the true occurrence count, not exponentially in it. -/
noncomputable section
namespace XuGap.ActualStationaryUnitaryWordDerivs948
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

structure LinkJet where
  f : ℝ→A
  d1 : ℝ→A
  d2 : ℝ→A
  d3 : ℝ→A

def word : List (LinkJet (A:=A))→ℝ→A
  | [],_=>1
  | e::p,t=>e.f t*word p t

def first : List (LinkJet (A:=A))→ℝ→A
  | [],_=>0
  | e::p,t=>e.d1 t*word p t+e.f t*first p t

def second : List (LinkJet (A:=A))→ℝ→A
  | [],_=>0
  | e::p,t=>e.d2 t*word p t+2 • (e.d1 t*first p t)+e.f t*second p t

def third : List (LinkJet (A:=A))→ℝ→A
  | [],_=>0
  | e::p,t=>e.d3 t*word p t+3 • (e.d2 t*first p t)+3 • (e.d1 t*second p t)+e.f t*third p t

omit [NormOneClass A] in theorem word_deriv (p:List (LinkJet (A:=A))) (t:ℝ)
    (h:∀ e∈p,HasDerivAt e.f (e.d1 t) t):
    HasDerivAt (word p) (first p t) t:=by
  induction p with
  | nil => simpa [word,first] using hasDerivAt_const t (1:A)
  | cons e p ih =>
    exact (h e (by simp)).mul (ih (fun a ha=>h a (by simp [ha])))

omit [NormOneClass A] in theorem first_deriv (p:List (LinkJet (A:=A))) (t:ℝ)
    (h:∀ e∈p,HasDerivAt e.f (e.d1 t) t)
    (h1:∀ e∈p,HasDerivAt e.d1 (e.d2 t) t):
    HasDerivAt (first p) (second p t) t:=by
  induction p with
  | nil => simpa [first,second] using hasDerivAt_const t (0:A)
  | cons e p ih =>
    have hh:=fun a ha=>h a (List.mem_cons_of_mem e ha)
    have d:=(h1 e (by simp)).mul (word_deriv p t hh)
    have f:=(h e (by simp)).mul (ih hh (fun a ha=>h1 a (by simp [ha])))
    convert d.add f using 1
    simp only [first,second]
    abel

omit [NormOneClass A] in theorem second_deriv (p:List (LinkJet (A:=A))) (t:ℝ)
    (h:∀ e∈p,HasDerivAt e.f (e.d1 t) t)
    (h1:∀ e∈p,HasDerivAt e.d1 (e.d2 t) t)
    (h2:∀ e∈p,HasDerivAt e.d2 (e.d3 t) t):
    HasDerivAt (second p) (third p t) t:=by
  induction p with
  | nil => simpa [second,third] using hasDerivAt_const t (0:A)
  | cons e p ih =>
    have hh:=fun a ha=>h a (List.mem_cons_of_mem e ha)
    have hh1:=fun a ha=>h1 a (List.mem_cons_of_mem e ha)
    have d:=(h2 e (by simp)).mul (word_deriv p t hh)
    have g:=((h1 e (by simp)).mul (first_deriv p t hh hh1)).const_smul (2:ℕ)
    have f:=(h e (by simp)).mul (ih hh hh1 (fun a ha=>h2 a (by simp [ha])))
    convert (d.add g).add f using 1
    simp only [second,third]
    abel

omit [NormedAlgebra ℝ A] in theorem word_bound (p:List (LinkJet (A:=A))) (t:ℝ)
    (h:∀ e∈p,‖e.f t‖≤1):‖word p t‖≤1:=by
  induction p with
  | nil => simp [word]
  | cons e p ih =>
    change ‖e.f t*word p t‖≤1
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul (h e (by simp)) (ih (fun a ha=>h a (by simp [ha]))) (norm_nonneg _) (by norm_num))

end XuGap.ActualStationaryUnitaryWordDerivs948
end
#print axioms XuGap.ActualStationaryUnitaryWordDerivs948.word_deriv
#print axioms XuGap.ActualStationaryUnitaryWordDerivs948.first_deriv
#print axioms XuGap.ActualStationaryUnitaryWordDerivs948.second_deriv
#print axioms XuGap.ActualStationaryUnitaryWordDerivs948.word_bound
