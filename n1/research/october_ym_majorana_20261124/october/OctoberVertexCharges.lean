-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.Films.Contact

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Bloch YM.Laurent YM.Exterior YM.Lattice Function Set
open scoped Matrix.Norms.L2Operator Topology

private theorem compact_flux_bound {X ι α β : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {S : Set X} (hs : IsCompact S) (f : ι → X → CompM α β)
    (regular : ∀ i x, x ∈ S → BillD (f i) x) :
    ∃ C : ℝ, ∀ i x, x ∈ S → vflux (f i x) ≤ C := by
  have local_bound (i : ι) : ∃ A : ℝ, ∀ x ∈ S, vflux (f i x) ≤ A := by
    have cont : ContinuousOn (fun x => vflux (f i x)) S := by
      intro x hx
      have matrix : ContinuousAt (f i) x :=
        continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => (regular i x hx a b).continuousAt
      exact matrix.norm.continuousWithinAt
    obtain ⟨A,hA⟩ := (hs.image_of_continuousOn cont).bddAbove
    exact ⟨A,fun x hx => hA ⟨x,hx,rfl⟩⟩
  choose A hA using local_bound
  obtain ⟨C,hC⟩ := (Set.finite_range A).bddAbove
  exact ⟨C,fun i x hx => (hA i x hx).trans (hC ⟨i,rfl⟩)⟩

/-- For a finite film, holomorphy on all routed momenta and lattice periodicity
    bound its zero-, one- and two-insertion matrices on the quarter-width strip. -/
theorem basic_vertex_charges {ι α β : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {F : Film ι α β} {σ : ℝ} (hs : 0 < σ) (h : Play F σ) :
    ∃ C : ℝ, Charges (Slab.basic α) (Slab.basic β) F (σ/4) C := by
  let S := pier (σ/4)
  have compact : IsCompact S := pier_compact _ (by positivity)
  have narrow {p : Momentum} (hp : p ∈ S) : p ∈ strip σ :=
    fun i => (hp.2 i).trans_lt (by linarith)
  have avenue {p q : Momentum} (hp : p ∈ S) (hq : q ∈ S) : Avenue σ p q := by
    refine ⟨narrow hp,narrow hq,fun i => ?_⟩
    change |(q i).im + (p i).im| < σ
    exact (abs_add_le ..).trans_lt (by linarith [hp.2 i,hq.2 i])
  have route {p q r : Momentum} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
      Boulevard σ p q r := by
    refine ⟨avenue hp hr,avenue hq hr,fun i => ?_⟩
    change |(r i).im + ((p i).im + (q i).im)| < σ
    exact (abs_add_le ..).trans_lt (by linarith [abs_add_le (p i).im (q i).im,hp.2 i,hq.2 i,hr.2 i])
  obtain ⟨A,hA⟩ := compact_flux_bound compact (fun _ : Unit => F.tab)
    (fun _ _ hp => h.tab.shape (narrow hp))
  obtain ⟨B,hB⟩ := compact_flux_bound (compact.prod compact) (fun i => uncurry (F.spot i))
    (fun i _ hz => (h.spot i).shape (avenue hz.1 hz.2))
  obtain ⟨D,hD⟩ := compact_flux_bound (compact.prod (compact.prod compact))
    (fun i : ι × ι => road3 (F.arch i.1 i.2))
    (fun i _ hz => (h.arch i.1 i.2).shape (route hz.1 hz.2.1 hz.2.2))
  have reduce (p : Momentum) (hp : p ∈ strip (σ/4)) : ∃ k ∈ S, rolls k p := by
    obtain ⟨k,hk,periodic⟩ := Nave.roll p
    exact ⟨k,⟨hk,fun i => (skyPeriod hp periodic.symm i).le⟩,periodic⟩
  refine ⟨max A (max B D),h.mono (by linarith),?_,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk,pk⟩ := reduce p hp
    simpa [serial,carryM,Slab.basic,← h.tab.shifts pk (narrow hk)] using
      (hA () k hk).trans (le_max_left A (max B D))
  · intro i p q hp
    obtain ⟨k,hk,pk⟩ := reduce p hp.side
    obtain ⟨l,hl,ql⟩ := reduce q hp.basic
    simpa [serial,carryM,Slab.basic,uncurry,← (h.spot i).shifts pk ql (avenue hk hl)] using
      (hB i (k,l) ⟨hk,hl⟩).trans ((le_max_left B D).trans (le_max_right A (max B D)))
  · intro i j p q r hp
    obtain ⟨k,hk,pk⟩ := reduce p hp.oneWay.side
    obtain ⟨l,hl,ql⟩ := reduce q hp.second.side
    obtain ⟨m,hm,rm⟩ := reduce r hp.oneWay.basic
    simpa [serial,carryM,Slab.basic,road3,← (h.arch i j).shifts pk ql rm (route hk hl hm)] using
      (hD (i,j) (k,l,m) ⟨hk,hl,hm⟩).trans ((le_max_right B D).trans (le_max_right A (max B D)))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.basic_vertex_charges
