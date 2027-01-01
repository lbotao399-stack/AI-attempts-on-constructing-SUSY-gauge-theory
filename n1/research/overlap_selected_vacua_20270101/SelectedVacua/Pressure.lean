import SelectedVacua.Select
import SelectedVacua.Numerator
import PressureRatio.Inputs

/-! Undo the physical offsets as in PressureRatio.Choice. Keep the Lebesgue measure in the original coupling variable. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ}

theorem pressure_set (lat : Lattices F j l) (hK : 0 < K)
    (S : Disk F) (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S) {u : ℕ → ℝ} (v : Comparison S (l*K) C u)
    (lower : RawFloor F (l*K) C u η) (floor : LateFloor S (l*K))
    (links : Narrow F l K C) (sign : AtScaleSign S (l*K) C u)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ x ∂volume.restrict (Energy.cut F hc (Recon.room hc width)).I, Q n x) :
    ∃ E : Set ℝ, MeasurableSet E ∧ η ≤ volume.real E ∧ E ⊆ window F C ∧
      ∀ x ∈ E, x ∈ (Energy.cut F hc (Recon.room hc width)).I ∧ (∀ n, Q n x) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hu : StrictMono c),
        Energy.Choice ((F.tr x).sub p c hp hu) ∧
        BoundsSplit.VacuumLower (tr := (F.tr x).sub p c hp hu)
          (fun i N => S.w x (p i) (c N)) := by
  have sl : Lattices (strip F hc width) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  obtain ⟨A,hA,price⟩ := prepare lat size floor v hc width
  obtain ⟨a,b,base,ok⟩ := grace (K := K) (C := C) price links
  have g := raw_frame sl hK hc le_rfl size hA base
  have reduced : AtScaleSign (restrictDisk hc width S) (l*K) C u := by
    intro B ε hε
    filter_upwards [sign B ε hε] with i hi
    intro x hx c h H r e z
    exact hi x hx c h H r e ⟨z.pos,z.vacuum,z.ratio,z.energy⟩
  have f : Input (completed (restrictDisk hc width S) (l*K) K C a b A) (fun i => u (a+i)) :=
    ⟨g,raw_point sl hA base,transmit_weight v.1,transmit_sign ok rfl reduced⟩
  have t := retain_floor ok hc rfl (u := u) v.1 lower
  have sub : window F C ⊆ (Energy.cut F hc (Recon.room hc width)).I :=
    Icc_subset_Icc le_rfl ((sub_le_self _ hc.le).trans width)
  have good : ∀ᵐ x ∂volume.restrict (window F C), x ∈ window F C ∧ ∀ n, Q n x :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.2 cond))
  obtain ⟨E,me,wE,rE⟩ := select_set f t good
  have keep : E ⊆ window F C := fun x hx => (rE x hx).1.1
  refine ⟨E,me,volume_of_subset keep me wE,keep,?_⟩
  intro x xE
  obtain ⟨⟨hx,hQ⟩,hx',q,c,H,r,e,hq,hs,w,te,B,jb⟩ := rE x xE
  let p := (fun i => (a+i)*(l*K)) ∘ q
  have hp : StrictMono p := (translated_period a _ (Nat.mul_pos lat.pos hK)).comp hq
  have hu : StrictMono (fun n => b+c n) := fun _ _ k => Nat.add_lt_add_left (hs k) b
  refine ⟨sub hx,hQ,p,_,hp,hu,?_⟩
  apply restore S x hp hu (H := fun n _ => H n) (r := fun n _ => r n) (e := fun n _ => e n) _ te jb
  intro i
  have z := late_at ok hs hx' (w i)
  exact ⟨z.pos,z.vacuum,z.ratio,z.energy⟩

end SelectedVacua

#print axioms SelectedVacua.pressure_set
