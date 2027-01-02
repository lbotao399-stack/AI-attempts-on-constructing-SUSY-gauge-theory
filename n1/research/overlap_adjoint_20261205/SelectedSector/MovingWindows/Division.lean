import MovingWindows.Match

/-! Pass from derivatives of a normalized density to its literal successive derivatives divided by its center value. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 OrderedLinks Filter Topology
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {f : Config m → ℂ} {c : ℂ}

theorem product (p : regular 1 f h V) (c : ℂ) :
    regular 1 (fun Z => f Z*c) h V ∧
    successive 1 (fun Z => f Z*c) h V = successive 1 f h V*c := by
  induction n generalizing V with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [regular] at p
    have e := p.2.mono fun s a => ih a
    have eq : (fun s => successive 1 (fun Z => f Z*c) (Fin.tail h) (turn 1 (h 0) s V)) =ᶠ[𝓝 0]
        (fun s => successive 1 f (Fin.tail h) (turn 1 (h 0) s V)*c) :=
      e.mono fun _ q => q.2
    rw [regular,successive,successive]
    refine ⟨⟨(p.1.mul_const c).congr_of_eventuallyEq eq,e.mono fun _ q => q.1⟩,?_⟩
    rw [eq.deriv_eq,deriv_mul_const p.1]

theorem division (hc : c ≠ 0) (p : regular 1 (fun Z => f Z/c) h V) :
    regular 1 f h V ∧ successive 1 (fun Z => f Z/c) h V = successive 1 f h V/c := by
  have x := product p c
  simp only [div_mul_cancel₀ _ hc] at x
  exact ⟨x.1,(eq_div_iff hc).mpr x.2.symm⟩

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.product
#print axioms XuGap.MovingWindows.division
