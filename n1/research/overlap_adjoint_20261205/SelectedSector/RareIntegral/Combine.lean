import RareIntegral.Whole

/-! Commute the finite sum of branches with the genuine successive ordered derivatives. Every shorter derivative is regular on the required neighborhood. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (successive regular turn ordered slots)
open Filter Topology
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {ι : Type} [Fintype ι] {f : ι → Config m → ℂ} {g : Config m → ℂ}

theorem combine (p : ∀ i, regular 1 (f i) h V) :
    regular 1 (fun Z => ∑ i, f i Z) h V ∧
    successive 1 (fun Z => ∑ i, f i Z) h V = ∑ i, successive 1 (f i) h V := by
  induction n generalizing V with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    simp only [regular] at p
    have a := eventually_all.mpr (fun i => (p i).2)
    let U := fun i (r : ℝ) => successive 1 (f i) (Fin.tail h) (turn 1 (h 0) r V)
    have q : (fun r => successive 1 (fun Z => ∑ i, f i Z) (Fin.tail h) (turn 1 (h 0) r V))
        =ᶠ[𝓝 0] (fun r => ∑ i, U i r) := a.mono fun _ e => (ih e).2
    have d : HasDerivAt (fun r => ∑ i, U i r) (∑ i, deriv (U i) 0) 0 :=
      HasDerivAt.fun_sum fun i _ => (p i).1.hasDerivAt
    simp only [regular,successive]
    exact ⟨⟨d.differentiableAt.congr_of_eventuallyEq q,a.mono fun _ e => (ih e).1⟩,
      q.deriv_eq.trans d.deriv⟩

theorem restore (p : ∀ i, regular 1 (f i) h V)
    (eq : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), let Z := ordered (slots h) V 1 w
      g Z = ∑ i, f i Z) :
    regular 1 g h V ∧ successive 1 g h V = ∑ i, successive 1 (f i) h V := by
  have e := combine p
  have r := ObservedIntegral.along eq e.1
  exact ⟨r.1,r.2.trans e.2⟩

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.combine
#print axioms XuGap.RareIntegral.restore
