import TrialShift.Ready

/-! Selection after an arbitrarily late start and finitely many exceptions per retained period. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

theorem late_choice (lat : Lattices F j l) (hK : 0 < K)
    (S : Disk F) (h0 : 0 < C) (width : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S) (tw : TwistBound S) (pt : PointFloor S (l*K))
    (links : Late F l K C) (sign : EnergyNonneg S)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ x ∂volume.restrict (Energy.cut F h0 (Recon.room h0 width)).I, Q n x) :
    ∃ x ∈ (Energy.cut F h0 (Recon.room h0 width)).I, (∀ n, Q n x) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((F.tr x).sub p c hp hc) ∧
        BoundsSplit.VacuumLower (tr := (F.tr x).sub p c hp hc)
          (fun i N => S.w x (p i) (c N)) := by
  obtain ⟨A, ha, _, price⟩ := priced_of_point lat size tw pt
  obtain ⟨a,b,base,ok⟩ := usable_tail price links
  have g := ready lat hK h0 width size tw sign ha base ok
  obtain ⟨q,hq,h⟩ := real_selection g
  have vol : volume (inner F C) ≠ 0 := real_core_pos g
  have sub : inner F C ⊆ (Energy.cut F h0 (Recon.room h0 width)).I :=
    Icc_subset_Icc le_rfl (sub_le_self _ h0.le)
  haveI : NeBot (ae (volume.restrict (inner F C))) :=
    ae_neBot.2 fun t => vol (Measure.restrict_eq_zero.1 t)
  have r : ∀ᵐ x ∂volume.restrict (inner F C), x ∈ inner F C := ae_restrict_mem measurableSet_Icc
  obtain ⟨x,hx,hQ,c,H,r,e,hc,hx',m,t,z,hz,B,w⟩ :=
    (r.and ((ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.2 cond)).and h)).exists
  let p := (fun i => (a+i)*(l*K)) ∘ q ∘ z
  have hp : StrictMono p := (translated_period a _ (Nat.mul_pos lat.pos hK)).comp (hq.comp hz)
  have hu : StrictMono (fun n => b+c n) := fun _ _ k => Nat.add_lt_add_left (hc k) b
  refine ⟨x,sub hx,hQ,p,_,hp,hu,?_⟩
  apply restore S x hp hu (H := H ∘ q ∘ z) (r := r ∘ q ∘ z) (e := e ∘ q ∘ z) _
    (t.comp hz.tendsto_atTop) w
  intro i
  exact late_at ok hc hx' (m (q (z i))).1

end TrialShift

#print axioms TrialShift.late_choice
