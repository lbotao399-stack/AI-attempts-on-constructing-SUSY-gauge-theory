import Recovered.Inner

/-! Choose all local shells and the original uncut sector on one pair of nested subsequences. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}


theorem inner_lawful (L : Micro S) (k : ℕ) {r : ℝ} (a : 0 < r) :
    lawfulPair (innerLaw L k a) := by
  have v := divisor_pos L k a
  refine ⟨fun h p => ?_,fun h => ?_,?_⟩
  · rw [inner_value]
    exact mul_nonneg (inv_pos.mpr v).le (amount_pos L (fun x => mul_nonneg (shell_pos _ x) (p x)))
  · have e : shell k*flipPair h = flipPair (shell k*h) := by
      ext x
      change shell k x * h x.swap = shell k x.swap * h x.swap
      rw [shell_symm]
    rw [inner_value,inner_value,e,amount_symm]
  rw [inner_value,mul_one,inv_mul_le_iff₀ v,mul_one]
  exact le_add_of_nonneg_left a.le

def pack (P : ∀ k, 0 < R k) (L : Micro S) : PairStage × (ℕ → PairBall) :=
  (pairStage L,fun k => innerLaw L k (P k))

structure ShellSelection (P : ∀ k, 0 < R k) (z₀ : SectorLimits F I) where
  row : ℕ → ℕ → PairBall
  out : ℕ → PairBall
  inner : ∀ i k, Tendsto
    (fun j => innerLaw (F.fixed (I i) (z₀.φ j)) k (P k)) atTop (𝓝 (row i k))
  outer : ∀ k, Tendsto (fun i => row (z₀.ψ i) k) atTop (𝓝 (out k))

theorem select_thin (F : Boxes S) (I : ℕ → ℕ) (q : ℕ → ℕ) (r : StrictMono q)
    (P : ∀ k, 0 < R k) :
    ∃ z : SectorLimits F I, Nonempty (ShellSelection P z) ∧ Set.range z.φ ⊆ Set.range q := by
  letI := pair_compact
  letI := pair_countable
  obtain ⟨N,u⟩ := on_stages F
  obtain ⟨g,y,φ,ψ,h,b,t,a,c⟩ := ordered_selection
    (fun i j => pack P (F.fixed (I i) (q j))) (stages ×ˢ Set.univ)
    (compact_stages.prod isCompact_univ)
    (fun i => (r.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
      fun _ e => ⟨(u _ _ e).2.2.2.2,Set.mem_univ _⟩)
  let z : SectorLimits F I := ⟨q ∘ φ,ψ,r.comp h,b,fun i => (g i).1,y.1,
    fun i => ⟨(t i).1.1,(continuous_fst.tendsto (g i)).comp (t i).2⟩,
    a.1,(continuous_fst.tendsto y).comp c⟩
  refine ⟨z,⟨⟨fun i => (g i).2,y.2,fun i k =>
    tendsto_pi_nhds.mp ((continuous_snd.tendsto (g i)).comp (t i).2) k,
    fun k => tendsto_pi_nhds.mp ((continuous_snd.tendsto y).comp c) k⟩⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨φ j,rfl⟩

theorem select_track (P : ∀ k, 0 < R k) (F : Boxes S) (I : ℕ → ℕ) :
    ∃ z : SectorLimits F I, Nonempty (ShellSelection P z) := by
  obtain ⟨z,h,_⟩ := select_thin F I id strictMono_id P
  exact ⟨z,h⟩

#print axioms XuGap.MagneticGrid.Recovered.inner_lawful
#print axioms XuGap.MagneticGrid.Recovered.pack
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection
#print axioms XuGap.MagneticGrid.Recovered.select_thin
#print axioms XuGap.MagneticGrid.Recovered.select_track

end XuGap.MagneticGrid.Recovered
end
