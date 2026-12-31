import VacuumShare.Original
import VacuumShare.Cost
import VacuumShare.Grace
import VacuumShare.Sign
import VacuumShare.Detect

/-! Select from the original family on a fixed strip. Common auxiliary limits are undone before returning the original lattice sequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem choose_visible (lat : Lattices F j l) (hK : 0 < K)
    (S : Disk F) (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S) (v : Visible F (l*K) C) (floor : LateFloor S (l*K))
    (links : Narrow F l K C) (sign : WeightedSign S (l*K) C)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ x ∂volume.restrict (Energy.cut F hc (Recon.room hc width)).I, Q n x) :
    ∃ x ∈ (Energy.cut F hc (Recon.room hc width)).I, (∀ n, Q n x) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hu : StrictMono c),
        Energy.Choice ((F.tr x).sub p c hp hu) ∧
        BoundsSplit.VacuumLower (tr := (F.tr x).sub p c hp hu)
          (fun i N => S.w x (p i) (c N)) := by
  have sl : Lattices (strip F hc width) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  obtain ⟨A,hA,price⟩ := late_prices lat size floor v hc width
  obtain ⟨a,b,base,ok⟩ := grace (K := K) (C := C) price links
  have g := raw_frame sl hK hc le_rfl size hA base
  have reduced : WeightedSign (restrictDisk hc width S) (l*K) C := by
    intro B ε hε
    filter_upwards [sign B ε hε] with i hi
    intro x hx c h H r e z
    exact hi x hx c h H r e ⟨z.pos,z.vacuum,z.ratio,z.energy⟩
  have u := auxiliary g (raw_point sl hA base) (raw_sign ok rfl reduced)
  have t := shown ok hc rfl v
  have sub : window F C ⊆ (Energy.cut F hc (Recon.room hc width)).I :=
    Icc_subset_Icc le_rfl ((sub_le_self _ hc.le).trans width)
  have good : ∀ᵐ x ∂volume.restrict (window F C), x ∈ window F C ∧ ∀ n, Q n x :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.2 cond))
  obtain ⟨x,⟨hx,hQ⟩,hx',q,c,H,r,e,hq,hs,w,te,B,jb⟩ := choose_auxiliary g u t good
  let p := (fun i => (a+i)*(l*K)) ∘ q
  have hp : StrictMono p := (translated_period a _ (Nat.mul_pos lat.pos hK)).comp hq
  have hu : StrictMono (fun n => b+c n) := fun _ _ k => Nat.add_lt_add_left (hs k) b
  refine ⟨x,sub hx,hQ,p,_,hp,hu,?_⟩
  apply restore S x hp hu (H := fun n _ => H n) (r := fun n _ => r n) (e := fun n _ => e n) _ te jb
  intro i
  have z := late_at ok hs hx' (w i)
  exact ⟨z.pos,z.vacuum,z.ratio,z.energy⟩

end VacuumShare

#print axioms VacuumShare.choose_visible
