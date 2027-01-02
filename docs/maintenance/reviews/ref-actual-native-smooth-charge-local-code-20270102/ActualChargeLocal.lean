import YM.CF.Vp929.Retag.Entry

set_option autoImplicit false
noncomputable section
namespace YM.WilsonStartup
open Function Filter Tensor RG Wilson Lattice Design Work
open scoped Topology ContDiff Matrix.Norms.Frobenius BigOperators Classical
variable {G : Gauge} {n : Side} (c : Clip) (b : BudgetPoint)

namespace Key
variable (i : Key n)

/-- The actual inspected skin is inside the native retained halo, using the
author's existing conservative inspect_dist bound. -/
lemma inspected_skin_subset (hb : 12 ≤ b.B) :
    inspected i.skin ⊆ halo b.B {i.native} := by
  intro z hz
  obtain ⟨y,hy,hyz⟩ := Extra.Iteration.Shapes.inspect_dist i.skin hz
  have hnear := i.nearby hy
  have h : separation i.native z ≤ b.B :=
    (separation_triangle i.native y z).trans (by
      rw [separation_comm y z]
      omega)
  exact halo_spec.mpr ⟨_,Finset.mem_singleton_self _,h⟩

/- Proof with explicit nearby bound; used by the native local charge lemma. -/
lemma owed_local (h : Decent c b) (hb : 12 ≤ b.B) :
    LocalOn (halo b.B {i.native}) (owed c b i (G:=G)) := by
  intro U V he
  have ht := kept_reads c b i h U V he
  have hr := i.readable U V he i.root (by simpa [root] using h.radius)
  have hc (W : Config G n) := Face.send_price W i.root i.1 i.native G.chord G.chord_inv fun k g => G.chord_conj g k
  have hp (W : Config G n) := Face.send_price W i.root i.1 i.native G.price G.price_inv fun k g => G.price_conj g k
  have hk (W : Config G n) := Face.send_price W i.root i.1 i.native (fun w => ‖G.curvature w‖)
    (by simp) (fun k g => by simp [Gauge.curvature_conjugate])
  have hI : inspected i.skin ⊆ halo b.B {i.native} := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := Extra.Iteration.Shapes.inspect_dist i.skin hz
    have hnear := i.nearby hy
    have hs : separation i.native z ≤ b.B :=
      (separation_triangle i.native y z).trans (by
        rw [separation_comm y z]
        omega)
    exact halo_spec.mpr ⟨_,Finset.mem_singleton_self _,hs⟩
  have hflags := flags_agree b.threshold U V i.skin (agrees_mono he hI)
  have hL : Healthy b.threshold i.skin U = Healthy b.threshold i.skin V := by
    unfold Healthy
    simpa [Finset.disjoint_iff_inter_eq_empty] using (show
      (i.skin ∩ flags b.threshold U = ∅) =
        (i.skin ∩ flags b.threshold V = ∅) from by rw [hflags])
  simp only [decide_eq_decide] at ht
  simp only [owed,due,← spins_healthy,show i.root.1=0 from rfl,hL,ht]
  simp only [frame,hc,hp,hk,hr]
end Key

theorem charge_local (h : Decent c b) (hb : 12 ≤ b.B) (D : Support n) :
    LocalOn (region b D) (charge c b D (G:=G)) := by
  intro U V he
  unfold charge
  refine congr_arg (share*·) (Finset.sum_congr rfl (fun i _ => ?_))
  by_cases hi : i.native ∈ halo b.B D
  · rw [if_pos hi,if_pos hi]
    exact Key.owed_local c b i h hb U V
      (agrees_mono he (region_test b (D:=D) (x:=i.native) hi))
  · exact (if_neg hi).trans (if_neg hi).symm

theorem inspected_inventory_subset (hb : 12 ≤ b.B) (D : Support n) :
    inspected D ⊆ region b D := by
  intro z hz
  obtain ⟨y,hy,hyz⟩ := Extra.Iteration.Shapes.inspect_dist D hz
  refine Finset.mem_biUnion.mpr ⟨y,hy,(mem_pad ..).mpr ?_⟩
  rw [separation_comm]
  omega

#print axioms charge_local
#print axioms inspected_inventory_subset
end YM.WilsonStartup
end
