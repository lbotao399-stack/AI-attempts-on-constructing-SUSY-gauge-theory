import XuGap.ActualMagneticPathTransport
import XuGap.NativePSU2947
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Literal original lifted signed link paths, ordered exp of real
Lie-log coordinates. Derivatives through third order retain each
occurrence, including repeated links and inverse endpoint shifts. -/
noncomputable section
namespace XuGap.ActualStationaryPathForceJets948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open NormedSpace

abbrev Link := Site × Fin 4
abbrev Occurrence := Site × Step
abbrev LinkLog := Site → Fin 4 → Mat

def signedLog (A : LinkLog) (x : Site) (s : Step) : Mat :=
  if s.2 then A x s.1 else -(A (x+stepVector s) s.1)

theorem signed_reverse (A : LinkLog) (x : Site) (s : Step) :
    signedLog A (x+stepVector s) (opposite s) = -signedLog A x s := by
  have h : x+stepVector s+stepVector (opposite s)=x := by
    rw [add_assoc,stepVector_opposite,add_zero]
  rcases s with ⟨i,b⟩
  cases b <;> simp [opposite] at h <;> simp [signedLog,opposite,h]

def occurrences : Site → List Step → List Occurrence
  | _,[] => []
  | x,s::p => (x,s)::occurrences (x+stepVector s) p

def actualLogs (A : LinkLog) (x : Site) (p : List Step) : List Mat :=
  (occurrences x p).map (fun e=>signedLog A e.1 e.2)

def edgeExp (A : LinkLog) (t : ℝ) (x : Site) (s : Step) : Mat := exp ℝ (t • signedLog A x s)

theorem true_inverse (A : LinkLog) (t : ℝ) (x : Site) (s : Step) :
    edgeExp A t x s*edgeExp A t (x+stepVector s) (opposite s)=1 := by
  rw [edgeExp,edgeExp,signed_reverse,smul_neg]
  rw [←exp_add_of_commute (Commute.neg_right (Commute.refl _)),add_neg_cancel,exp_zero]

def word : List Mat → ℝ → Mat
  | [],_ => 1
  | a::p,t => exp ℝ (t • a)*word p t

def first : List Mat → ℝ → Mat
  | [],_ => 0
  | a::p,t => exp ℝ (t • a)*a*word p t+exp ℝ (t • a)*first p t

def second : List Mat → ℝ → Mat
  | [],_ => 0
  | a::p,t => exp ℝ (t • a)*a^2*word p t+
      2 • (exp ℝ (t • a)*a*first p t)+exp ℝ (t • a)*second p t

def third : List Mat → ℝ → Mat
  | [],_ => 0
  | a::p,t => exp ℝ (t • a)*a^3*word p t+
      3 • (exp ℝ (t • a)*a^2*first p t)+3 • (exp ℝ (t • a)*a*second p t)+
      exp ℝ (t • a)*third p t

theorem exact_path_word (A : LinkLog) (x : Site) (p : List Step) (t : ℝ) :
    pathTransport stepVector (edgeExp A t) x p = word (actualLogs A x p) t := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [pathTransport,actualLogs,occurrences,word,edgeExp,ih]

theorem exp_pow_deriv (a : Mat) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s=>exp ℝ (s • a)*a^k) (exp ℝ (t • a)*a^(k+1)) t := by
  convert (hasDerivAt_exp_smul_const a t).mul (hasDerivAt_const t (a^k)) using 1
  have h : a^k*a = a*a^k := (Commute.refl a).pow_right k |>.eq.symm
  rw [mul_zero,add_zero,pow_succ, mul_assoc,←h]

theorem word_deriv (p : List Mat) (t : ℝ) : HasDerivAt (word p) (first p t) t := by
  induction p with
  | nil=>simpa [word,first] using hasDerivAt_const t (1:Mat)
  | cons a p ih=>exact (hasDerivAt_exp_smul_const a t).mul ih

theorem first_deriv (p : List Mat) (t : ℝ) : HasDerivAt (first p) (second p t) t := by
  induction p with
  | nil=>simpa [first,second] using hasDerivAt_const t (0:Mat)
  | cons a p ih=>
    have d := (exp_pow_deriv a 1 t).mul (word_deriv p t)
    have e := (hasDerivAt_exp_smul_const a t).mul ih
    convert d.add e using 1 <;> simp only [first,second,pow_one,Nat.reduceAdd]
    abel

theorem second_deriv (p : List Mat) (t : ℝ) : HasDerivAt (second p) (third p t) t := by
  induction p with
  | nil=>simpa [second,third] using hasDerivAt_const t (0:Mat)
  | cons a p ih=>
    have d := (exp_pow_deriv a 2 t).mul (word_deriv p t)
    have e := ((exp_pow_deriv a 1 t).mul (first_deriv p t)).const_smul (2:ℕ)
    have f := (hasDerivAt_exp_smul_const a t).mul ih
    convert (d.add e).add f using 1 <;> simp only [second,third,pow_one,Nat.reduceAdd]
    abel

theorem word_zero (p : List Mat) : word p 0=1 := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp [word,ih,exp_zero]

/-- Original full first variation is the sum of all actual oriented
link occurrences, including repeats and negative steps. -/
theorem first_zero (p : List Mat) : first p 0=p.sum := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp [first,ih,word_zero,exp_zero]

theorem actual_first (A : LinkLog) (x : Site) (p : List Step) :
    HasDerivAt (fun t=>pathTransport stepVector (edgeExp A t) x p) (actualLogs A x p).sum 0 := by
  rw [←first_zero]
  exact (word_deriv _ _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>exact_path_word A x p t)

end XuGap.ActualStationaryPathForceJets948
end

#print axioms XuGap.ActualStationaryPathForceJets948.signed_reverse
#print axioms XuGap.ActualStationaryPathForceJets948.true_inverse
#print axioms XuGap.ActualStationaryPathForceJets948.exact_path_word
#print axioms XuGap.ActualStationaryPathForceJets948.word_deriv
#print axioms XuGap.ActualStationaryPathForceJets948.first_deriv
#print axioms XuGap.ActualStationaryPathForceJets948.second_deriv
#print axioms XuGap.ActualStationaryPathForceJets948.actual_first
