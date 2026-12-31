import ChargeLimit.ContactPlaquette

/-! A one-link variation through admissible gauge fields tests every
oriented plaquette. There are at least two fine sites on each axis. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter
open scoped Topology

lemma move_nontrivial (x : Paper.Lattice (N*2)) (i : Fin 4) : x + unitStep i ≠ x := by
  have h2 : (N*2 : ℕ+).val ≠ 1 := by
    change N.val * 2 ≠ 1
    omega
  intro e
  have eq : unitStep (N:=N*2) i = 0 := add_left_cancel (e.trans (add_zero x).symm)
  have hi := congrFun eq i
  simp [unitStep] at hi
  have hv := congrArg (fun a : ZMod (N*2 : ℕ+).val => a.val) hi
  rw [ZMod.val_one'' h2,ZMod.val_zero] at hv
  exact Nat.one_ne_zero hv

lemma move_plaquette (x : Lattice N) {i k : Fin 4} (hne : i ≠ k) (t : ℝ) :
    plaquette (turnLink (fineSite x,i) 0 t (trivialField (N*2))) (fineSite x) i k =
      arc 0 t := by
  have h := move_nontrivial (fineSite x) k
  simp [plaquette,turnLink,trivialField,Function.update,h,hne.symm]

lemma curvature_continuous (x : Lattice N) (i k : Fin 4) : Continuous (curvature x i k) :=
  energy_continuous.comp (plaquette_continuous _ _ _)

theorem positive_near (x : Lattice N) {i k : Fin 4} (hne : i ≠ k)
    (S : Set (GaugeField (N*2))) (hS : S ∈ 𝓝 (trivialField (N*2))) :
    ∃ U ∈ S, 0 < curvature x i k U := by
  let path := fun t => turnLink (fineSite x,i) 0 t (trivialField (N*2))
  have hg : Continuous path := turnLink_path _ _ _
  have h0 : path 0 = trivialField (N*2) := turnLink_zero _ _ _
  have h : ∀ᶠ t in 𝓝 (0:ℝ), path t ∈ S := hg.continuousAt (x:=0)
    (show S ∈ 𝓝 (path 0) by rwa [h0])
  obtain ⟨t,ht,hpos,hlt⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), path t ∈ S ∧ t ∈ Set.Ioi (0:ℝ) ∧ t < Real.pi).exists
  refine ⟨path t,ht,?_⟩
  unfold path
  rw [curvature,move_plaquette x hne,energy_arc]
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt) _

end ChargeLimit.Contact
