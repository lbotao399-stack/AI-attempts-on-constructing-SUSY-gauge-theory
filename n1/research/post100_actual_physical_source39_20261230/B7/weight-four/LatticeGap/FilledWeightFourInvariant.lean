import LatticeGap.FilledWeightFourCarrier
/-! Actual gauge-singlet dimension eight top carriers. Finite coefficient
linear combinations preserve the zero-contact reading; the lower spin-pair
contact remains separate from this top block. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFour
open FilledCentered
variable {n : ℕ} [NeZero n]

def spinSinglet (μ α β : Fin 4) : Raw := ∑ c : Fin 3, spinPairRaw μ α β c
def gaugeSinglet (ρ σ ξ ν : Fin 4) : Raw := ∑ c : Fin 3, gaugePairRaw ρ σ ξ ν c

theorem colorPair_invariant (u : SU2) (A B : Fin 3 → Raw)
    (hA : ∀ c, turn u (A c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • A b)
    (hB : ∀ c, turn u (B c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • B b) :
    turn u (∑ c : Fin 3, A c * B c) = ∑ c : Fin 3, A c * B c := by
  simp only [map_sum,map_mul,hA,hB]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : Fin 3, ∑ b : Fin 3,
        (∑ x : Fin 3, (adjColor u x y : ℂ) * (adjColor u x b : ℂ)) •
          (A b * B y) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_smul]
    _ = _ := by simp [FilledWeightThreeInvariant.adjoint_columns,ite_smul,eq_comm]

theorem spinSinglet_invariant (u : SU2) (μ α β : Fin 4) :
    turn u (spinSinglet μ α β) = spinSinglet μ α β := by
  simpa [spinSinglet,spinPairRaw,word] using
    (colorPair_invariant u (fun c => FreeAlgebra.ι ℂ (.gluino [] α,c))
      (fun c => FreeAlgebra.ι ℂ (.gluino [μ] β,c))
      (fun c => by simp [turn]) (fun c => by simp [turn]))

theorem gaugeSinglet_invariant (u : SU2) (ρ σ ξ ν : Fin 4) :
    turn u (gaugeSinglet ρ σ ξ ν) = gaugeSinglet ρ σ ξ ν := by
  simpa [gaugeSinglet,gaugePairRaw,word] using
    (colorPair_invariant u (fun c => FreeAlgebra.ι ℂ (.curv [] ρ σ,c))
      (fun c => FreeAlgebra.ι ℂ (.curv [] ξ ν,c))
      (fun c => by simp [turn]) (fun c => by simp [turn]))

theorem spinPair_mem (μ α β : Fin 4) (c : Fin 3) : spinPairRaw μ α β c ∈ rawDim 8 := by
  apply Submodule.subset_span
  refine ⟨[(.gluino [] α,c),(.gluino [μ] β,c)],?_,?_,rfl⟩
  · simp
  · norm_num [wordWeight,Letter.weight]

theorem gaugePair_mem (ρ σ ξ ν : Fin 4) (c : Fin 3) : gaugePairRaw ρ σ ξ ν c ∈ rawDim 8 := by
  apply Submodule.subset_span
  refine ⟨[(.curv [] ρ σ,c),(.curv [] ξ ν,c)],?_,?_,rfl⟩
  · simp
  · norm_num [wordWeight,Letter.weight]

theorem spinSinglet_mem (μ α β : Fin 4) : spinSinglet μ α β ∈ polyDim 8 := by
  refine ⟨?_,fun u => spinSinglet_invariant u μ α β⟩
  unfold spinSinglet
  exact Submodule.sum_mem _ (fun c _ => spinPair_mem μ α β c)

theorem gaugeSinglet_mem (ρ σ ξ ν : Fin 4) : gaugeSinglet ρ σ ξ ν ∈ polyDim 8 := by
  refine ⟨?_,fun u => gaugeSinglet_invariant u ρ σ ξ ν⟩
  unfold gaugeSinglet
  exact Submodule.sum_mem _ (fun c _ => gaugePair_mem ρ σ ξ ν c)

abbrev Plane := FilledWeightSevenHalves.Plane
def planeCode (p : Plane) : ℕ := 4*p.val.1.val+p.val.2.val
abbrev GaugeIndex := {p : Plane × Plane // planeCode p.1 ≤ planeCode p.2}
abbrev SpinIndex := Fin 4 × Fin 4 × Fin 4
abbrev TopIndex := GaugeIndex ⊕ SpinIndex

theorem gauge_count : Fintype.card GaugeIndex = 21 := by decide
theorem spin_count : Fintype.card SpinIndex = 64 := by decide
theorem top_count : Fintype.card TopIndex = 85 := by decide

def topRaw : TopIndex → Raw
  | .inl p => gaugeSinglet p.val.1.val.1 p.val.1.val.2 p.val.2.val.1 p.val.2.val.2
  | .inr p => spinSinglet p.1 p.2.1 p.2.2

theorem top_mem (p : TopIndex) : topRaw p ∈ polyDim 8 := by
  cases p with
  | inl p => exact gaugeSinglet_mem _ _ _ _
  | inr p => exact spinSinglet_mem _ _ _

theorem top_no_contact (hn : 1 < n) (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (p : TopIndex) : centeredPolyAt a U x (topRaw p) = polyAt a U x (topRaw p) := by
  cases p with
  | inl p => simp [topRaw,gaugeSinglet,gaugePair_no_contact _ ha]
  | inr p => simp [topRaw,spinSinglet,spinPair_no_contact hn _ ha]

#print axioms colorPair_invariant
#print axioms spinSinglet_invariant
#print axioms gaugeSinglet_invariant
#print axioms spinPair_mem
#print axioms gaugePair_mem
#print axioms spinSinglet_mem
#print axioms gaugeSinglet_mem
#print axioms gauge_count
#print axioms spin_count
#print axioms top_count
#print axioms top_mem
#print axioms top_no_contact
end LatticeGap.FilledWeightFour
end
