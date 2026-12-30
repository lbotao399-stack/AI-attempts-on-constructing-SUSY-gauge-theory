import Recovered.Joint

/-! Each local window has a separate compactification and its own escape alternative. -/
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
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


theorem ShellSelection.good (k : ℕ) : lawfulPair (Z.out k) :=
  lawful_limit (Z.outer k) (Eventually.of_forall fun i =>
    lawful_limit (Z.inner (z₀.ψ i) k) (Eventually.of_forall fun _ => inner_lawful _ _ _))

theorem ShellSelection.tends (k : ℕ) (h : C(PairBox,ℝ)) :
    Tendsto (fun u => (innerLaw (z₀.stage u) k (P k)).val h) inOrder
      (𝓝 ((Z.out k).val h)) :=
  ((pair_evaluation h).tendsto _).comp
    (through_order (fun i => Z.inner (z₀.ψ i) k) (Z.outer k))

def boundedShells (z : SectorLimits F I) :=
  ∀ k : ℕ, ∃ b : ℝ, ∃ᶠ u in inOrder, amount (z.stage u) (shell k) ≤ b

def ShellSelection.stays := ∀ k, (Z.out k).val 1 < 1

theorem ShellSelection.escape (e : (Z.out k).val 1 = 1) :
    Tendsto (fun u => amount (z₀.stage u) (shell k)) inOrder atTop := by
  have h := Z.tends k 1
  rw [e] at h
  refine tendsto_atTop.2 fun b => ?_
  have v := (tendsto_const_nhds (x:=b)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub h)
  have l := (tendsto_const_nhds (x:=R k)).mul h
  filter_upwards [v.eventually_lt l (by simpa using P k)] with u g
  rw [inner_spare,inner_value,mul_one,inv_mul_eq_div,←mul_div_assoc,←mul_div_assoc] at g
  have q := (div_lt_div_iff_of_pos_right (divisor_pos (z₀.stage u) k (P k))).mp g
  rw [mul_comm b] at q
  exact (lt_of_mul_lt_mul_left q (P k).le).le

theorem ShellSelection.stays_of_bound (a : boundedShells z₀) : Z.stays := by
  intro k
  refine lt_of_le_of_ne (Z.good k).2.2 fun e => ?_
  obtain ⟨b,u⟩ := a k
  obtain ⟨_,h,t⟩ := (u.and_eventually ((Z.escape e).eventually (eventually_gt_atTop b))).exists
  exact (not_lt_of_ge h) t

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.good
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.tends
#print axioms XuGap.MagneticGrid.Recovered.boundedShells
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.stays
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.escape
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.stays_of_bound

end XuGap.MagneticGrid.Recovered
end
