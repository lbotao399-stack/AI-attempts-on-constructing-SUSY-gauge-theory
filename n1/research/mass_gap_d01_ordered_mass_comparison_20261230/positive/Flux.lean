import PositiveMass.Ward
import LatticeDag.Energy

/-! The massless energy and partition ratio are fixed and the flux changes by a vanishing sum. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {L : Selection S → Mixture} {R' : Renormalization tr} {S' : Renormalization tr'}
variable {q e : ℕ → ℕ}
variable {P Q : Programme} {a : FieldNodes.Names}

theorem energy_choice (h : Energy.Choice tr) : Energy.Choice (massless tr) :=
  ⟨h.ratio,h.energy⟩

theorem current (h : SameCorr R S) (i : ℕ) (V : Fin 4 → Fin 2 → Label)
    (f : Fin 4 → Fin 2 → Test) :
    Tendsto (fun N => (∑ ν, R.corr i N (V ν) (f ν)) - ∑ ν, S.corr i N (V ν) (f ν))
      atTop (𝓝 0) := by
  simpa only [Finset.sum_sub_distrib,Finset.sum_const_zero] using
    (tendsto_finset_sum (f := fun ν N => R.corr i N (V ν) (f ν) - S.corr i N (V ν) (f ν))
      (a := fun _ => 0) Finset.univ (fun ν _ => h i _ (V ν) (f ν)))

theorem flux (h : SameCorr P.R Q.R) (hm : massless P.tr = massless Q.tr)
    (ha : Energy.BoxFlux Q a) : Energy.BoxFlux P a := by
  obtain ⟨κ,C,hκ,hf⟩ := ha
  refine ⟨κ,C,hκ,?_⟩
  intro μ α α' t g hg hp ε hε
  filter_upwards [hf μ α α' t g hg hp _ (half_pos hε)] with i hi
  intro r e hr h₀ h₁
  have he : Energy.energy P.tr i = Energy.energy Q.tr i :=
    by
      have eq := congrArg (fun tr => Energy.energy tr i) hm
      exact eq
  have hn : (fun N => Energy.ratio (P.tr.size i N) (P.tr.β i N)) =
      (fun N => Energy.ratio (Q.tr.size i N) (Q.tr.β i N)) :=
    by
      have eq := congrArg (fun tr : Trajectory => fun N => Energy.ratio (tr.size i N) (tr.β i N)) hm
      exact eq
  rw [hn] at h₀
  rw [he] at h₁
  let V := fun ν => ![a.Jb ν α',a.J μ α]
  let f := fun ν => ![Xi.partialT ν t,g]
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp (current h i V f)).eventually
    (ge_mem_nhds (half_pos hε))
  filter_upwards [hi r e hr h₀ h₁,ht] with N hN ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ ν, Q.R.corr i N (V ν) (f ν)) _).trans
    ((add_le_add ht hN).trans (by linarith))

#print axioms PositiveMass.energy_choice
#print axioms PositiveMass.current
#print axioms PositiveMass.flux

end PositiveMass
end
