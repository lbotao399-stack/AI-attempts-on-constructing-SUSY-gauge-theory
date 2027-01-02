import LocalRatios.Residual

/-! Preserve the full ordered product, including repeated indices and the terminal Gram factor. Each Gaussian endpoint retains its entire covariance row. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851 ActualSelectedWindowMean851
variable {G : Type} {m r : ℕ} [NeZero m] (π : G → Site m) {i j k : G} {a b : ℕ}
  {O : NativeWindowRoster G} {A A' : Matrix G G ℝ} {s s' : G → ℝ}
  (w : Windows π r O) (v : Range π r A)
variable [DecidableEq G] [Fintype G]
open Step17Source.Occupied.Marked
variable {I : Type} (loc : I ↪ G)

include w v in
theorem chain (i j : G) (l : List G) (h : ∀ k ∈ i::l, Agree π (r+(r+r)) A A' k) :
    actualRatioChain A (A*actualSymCovariance A O-1) i j l =
      actualRatioChain A' (A'*actualSymCovariance A' O-1) i j l := by
  induction l generalizing i with
  | nil => exact h i (by simp) i (same _ _ _) j
  | cons k l ih =>
    rw [actualRatioChain,actualRatioChain,defect π w v (h i (by simp)),
      ih k (fun z hz => h z (List.mem_cons_of_mem _ hz))]

include w v in
theorem coefficient (q : RatioLabel G I)
    (h : ∀ i ∈ ratioFullReads loc q, Agree π (r+(r+r)) A A' i)
    (f : ∀ i ∈ ratioFullReads loc q, ∀ k, near π (r+r) i k → s k = s' k)
    (β : ℂ) (g : ℝ) :
    ratioCoefficient A O s β g loc q = ratioCoefficient A' O s' β g loc q := by
  cases q with
  | linear i =>
    have e : loc i ∈ ratioFullReads loc (.linear i) := by simp [ratioFullReads]
    rw [ratioCoefficient,ratioCoefficient,linear π w v (h _ e) (f _ e)]
  | quadratic i j k l =>
    rw [ratioCoefficient,ratioCoefficient,chain π w v _ _ _ (fun z hz => h z ?_)]
    exact List.mem_append_left _ hz

omit [Fintype G] in
include w in
theorem endpoint (q : RatioLabel G I) (i : I) (u : i ∈ ratioEndpoints q)
    (h : ∀ k ∈ ratioFullReads loc q, Agree π (r+(r+r)) A A' k) (z : G) :
    actualSymCovariance A O (loc i) z = actualSymCovariance A' O (loc i) z := by
  have a : loc i ∈ ratioFullReads loc q := by
    cases q <;> simp only [ratioEndpoints,List.mem_cons,List.not_mem_nil,or_false] at u
    · subst i; simp [ratioFullReads]
    rcases u with rfl|rfl <;> simp [ratioFullReads]
  exact covariance π w (fun _ p => h _ a _ (mono π p (by omega))) z

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.chain
#print axioms XuGap.LocalRatios.coefficient
#print axioms XuGap.LocalRatios.endpoint
