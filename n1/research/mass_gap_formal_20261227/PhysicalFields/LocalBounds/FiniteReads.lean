import LocalBounds.RadiusOdd
import LocalBounds.Columns

/-!
Flatten finite sums of angular components without changing any of
their windows or approximating fields. Linear combinations of the two
columns use the complex coefficient and its conjugate, respectively.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4600

local notation "lo" => 𝓝[>] (0:ℝ)

variable {r u j L : ℝ}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {out : ℝ → H}

variable {ι : Type*} [Fintype ι]

omit [InnerProductSpace ℂ H] in
theorem Compose.flatten_reads {P : (ℝ → H) → Prop} {y : ι → ℝ → H}
    (h : ∀ i, ∃ (m : ℕ) (x : Fin m → ℝ → H), (∀ k, P (x k)) ∧
      y i =ᶠ[lo] fun e => ∑ k, x k e) :
    ∃ (m : ℕ) (x : Fin m → ℝ → H), (∀ k, P (x k)) ∧
      (fun e => ∑ i, y i e) =ᶠ[lo] fun e => ∑ k, x k e := by
  classical
  choose m x hp he using h
  let I := Σ i : ι, Fin (m i)
  let a := (Fintype.equivFin I).symm
  let v : I → ℝ → H := fun k => x k.1 k.2
  refine ⟨_,fun k => v (a k),fun k => hp _ _,?_⟩
  have h' : ∀ᶠ e in lo, ∀ i, y i e = ∑ k, x i k e := eventually_all.mpr he
  filter_upwards [h'] with e he'
  rw [show (∑ k, v (a k) e) = ∑ k, v k e from a.sum_comp (fun k => v k e)]
  simp only [he',I,Fintype.sum_sigma,v]

theorem Compose.sum_odd {y : ι → ℝ → H}
    (h : ∀ i, Timelike.OddRead G j (y i)) :
    Timelike.OddRead G j (fun e => ∑ i, y i e) :=
  flatten_reads (P := fun x => Nonempty (Timelike.OddPatch G H j x)) (y := y) h

theorem Compose.sum_even {y : ι → ℝ → H}
    (h : ∀ i, Timelike.EvenRead G j (y i)) :
    Timelike.EvenRead G j (fun e => ∑ i, y i e) :=
  flatten_reads (P := fun x => Nonempty (Timelike.EvenPatch G H j x)) (y := y) h

theorem Compose.sum_high {y : ι → ℝ → H}
    (h : ∀ i, Timelike.HighRead G (y i)) :
    Timelike.HighRead G (fun e => ∑ i, y i e) := by
  let P := fun x : ℝ → H => Timelike.OddRead G (3/2) x ∨
    Asymptotics.IsBigO lo x (fun e => e^3 * Real.sqrt e)
  have h' : ∀ i, ∃ (m : ℕ) (x : Fin m → ℝ → H), (∀ k, P (x k)) ∧
      y i =ᶠ[lo] fun e => ∑ k, x k e := by
    intro i
    obtain ⟨m,x,eq,hp⟩ := h i
    exact ⟨m,x,hp,eq⟩
  obtain ⟨m,x,hp,eq⟩ := flatten_reads h'
  exact ⟨m,x,eq,hp⟩

variable [CompleteSpace H] {R : Op H} {Ω : H}

theorem Compose.both_sum {P : (ℝ → H) → Prop}
    (linear : ∀ {y : ι → ℝ → H}, (∀ i, P (y i)) → P (fun e => ∑ i, y i e))
    {U : ι → ℝ → Op H} (h : ∀ i, both R Ω P (U i)) :
    both R Ω P (fun e => ∑ i, U i e) := by
  simp only [both,star_sum,ContinuousLinearMap.sum_apply,map_sum]
  exact ⟨linear (y := fun i e => R (U i e Ω)) fun i => (h i).1,
    linear (y := fun i e => R (star (U i e) Ω)) fun i => (h i).2⟩

theorem Compose.both_smul {P : (ℝ → H) → Prop}
    (linear : ∀ c : ℂ, ∀ {y : ℝ → H}, P y → P (fun e => c • y e))
    (c : ℂ) {U : ℝ → Op H} (h : both R Ω P U) :
    both R Ω P (fun e => c • U e) := by
  simp only [both,star_smul,ContinuousLinearMap.smul_apply,map_smul]
  exact ⟨linear c h.1,linear (star c) h.2⟩

#print axioms XuGap.Compose.flatten_reads
#print axioms XuGap.Compose.sum_odd
#print axioms XuGap.Compose.sum_even
#print axioms XuGap.Compose.sum_high
#print axioms XuGap.Compose.both_sum
#print axioms XuGap.Compose.both_smul
end XuGap
