import SelectedSector.Planes

/-! Rank and incidence survive the same subsequence. Vectors in
a limiting subspace admit explicit lifts by the moving projections. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

structure PlaneLimit (K : ℕ → Submodule ℂ H) where
  Q : H →L[ℂ] H
  conv : Tendsto (fun n => plane (K n)) atTop (𝓝 Q)

variable {K : ℕ → Submodule ℂ H} (D : PlaneLimit K)

def PlaneLimit.space : Submodule ℂ H := LinearMap.range D.Q.toLinearMap

theorem PlaneLimit.fixed {x : H} (hx : x ∈ D.space) : D.Q x = x := by
  obtain ⟨y,hy⟩ := hx
  have h : Tendsto (fun n => plane (K n) y) atTop (𝓝 x) := by
    rw [←hy]
    exact apply_limit D.conv tendsto_const_nhds
  have ht := apply_limit D.conv h
  simp only [plane_fixes _ (plane_inside _ _)] at ht
  exact tendsto_nhds_unique ht h

theorem PlaneLimit.lift {x : H} (hx : x ∈ D.space) :
    Tendsto (fun n => plane (K n) x) atTop (𝓝 x) := by
  have h := apply_limit D.conv (tendsto_const_nhds (x:=x))
  rwa [D.fixed hx] at h

theorem PlaneLimit.contains {u : ℕ → H} {x : H} (hu : ∀ n, u n ∈ K n)
    (h : Tendsto u atTop (𝓝 x)) : x ∈ D.space := by
  refine ⟨x,tendsto_nhds_unique (apply_limit D.conv h) ?_⟩
  exact h.congr' (Eventually.of_forall fun n => (plane_fixes _ (hu n)).symm)

theorem PlaneLimit.rank {d : ℕ} (hd : ∀ n, Module.finrank ℂ (K n) = d) :
    Module.finrank ℂ D.space = d := by
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp D.conv 1 zero_lt_one).exists
  rw [dist_eq_norm] at hn
  rw [←hd n]
  exact le_antisymm
    (inject_near (fun _ hx => D.fixed hx) (plane_inside _) ((norm_sub_rev _ _).trans_lt hn))
    (inject_near (fun _ hx => plane_fixes _ hx) (fun x => ⟨x,rfl⟩) hn)

def PlaneLimit.along {φ : ℕ → ℕ} (hφ : StrictMono φ) : PlaneLimit (K ∘ φ) :=
  ⟨D.Q,D.conv.comp hφ.tendsto_atTop⟩

theorem plane_limit (K : ℕ → Submodule ℂ H) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (PlaneLimit (K ∘ φ)) := by
  letI := FiniteDimensional.proper ℂ (H →L[ℂ] H)
  obtain ⟨Q,_,φ,hφ,e⟩ := (isCompact_closedBall (0 : H →L[ℂ] H) 1).tendsto_subseq
    (x:=fun n => plane (K n)) (fun n => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact plane_norm _))
  exact ⟨φ,hφ,⟨⟨Q,e⟩⟩⟩

#print axioms XuGap.SelectedSector.PlaneLimit
#print axioms XuGap.SelectedSector.PlaneLimit.space
#print axioms XuGap.SelectedSector.PlaneLimit.fixed
#print axioms XuGap.SelectedSector.PlaneLimit.lift
#print axioms XuGap.SelectedSector.PlaneLimit.contains
#print axioms XuGap.SelectedSector.PlaneLimit.rank
#print axioms XuGap.SelectedSector.PlaneLimit.along
#print axioms XuGap.SelectedSector.plane_limit
end XuGap.SelectedSector
