import ChargeLimit.PeriodTable

/-! Recover the permutation and discrete rotation laws from the
actual readings. The mixing entries can vary with the period. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {α : ℕ → Type} {n : ℕ} {χ : Fin 3} {i u v : ℕ → ℕ}

variable {F : ℕ → Table α} {f : Table α}

structure Symmetry (F : ℕ → Table α) (χ : Fin 3) : Prop where
  exchange : ∀ n (a : α n) (σ : Equiv.Perm (Fin n)), ∃ b : α n, ∃ s : ℂ,
    s*s = 1 ∧ ∀ X, Function.Injective X →
      Tendsto (fun k => F k n a X - s * F k n b (X ∘ σ)) atTop (𝓝 0)
  rotate : ∀ n (a : α n), ∃ m, ∃ b : Fin m → α n, ∃ c : ℕ → Fin m → ℂ,
    (∀ j, CauchySeq (fun k => c k j)) ∧ ∀ X, Function.Injective X →
      Tendsto (fun k => F k n a X - ∑ j, c k j * F k n (b j) (turn χ ∘ X)) atTop (𝓝 0)

namespace ReadsTable
variable (h : ReadsTable F f) (hs : Symmetry F χ)
include h hs

theorem exchange : Permutes (collected f) := by
  rintro n _ ⟨a,rfl⟩ σ
  obtain ⟨b,s,h1,hz⟩ := hs.exchange n a σ
  refine ⟨f n b,mem_range_self b,s,h1,fun X hx => sub_eq_zero.mp ?_⟩
  exact tendsto_nhds_unique ((h.point a hx).sub
    ((h.point b (hx.comp σ.injective)).const_mul s)) (hz X hx)

theorem rotation : Turns (collected f) χ := by
  rintro n _ ⟨a,rfl⟩
  obtain ⟨m,b,c,hc,hz⟩ := hs.rotate n a
  choose d hd using fun j => cauchySeq_tendsto_of_complete (hc j)
  refine ⟨m,fun j => f n (b j),fun j => mem_range_self _,d,fun X hx => sub_eq_zero.mp ?_⟩
  have ht := (turn_injective χ).comp hx
  exact tendsto_nhds_unique ((h.point a hx).sub
    (tendsto_finsetSum _ fun j _ => (hd j).mul (h.point (b j) ht))) (hz X hx)

end ReadsTable
end ChargeLimit.Heat.Period
