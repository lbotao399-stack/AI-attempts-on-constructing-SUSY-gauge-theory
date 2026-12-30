import SectorGap.GridBridge

/-!
# Necessity and sufficiency of the finite grid tests

For necessity, take a subsequence of offending cells and keep the
limiting location. For sufficiency, track the given coupling along
the very subsequence in LimitsAt. These are different compactness uses.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {η s C : ℝ}

theorem test_iff (size : PartitionSize S) (rate : CouplingRate S) (flux : FluxNonneg) (hη : 0 < η) :
    Test S i η s C ↔ ∀ x ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c →
      ∀ H r e, LimitsAt S x i c H r e → s*e ≤ C * Real.exp (η*H) := by
  constructor
  · intro t x hx c hc H r e lim
    obtain ⟨d,k,hd,hk,A,Q,Z,w,f⟩ := at_point (i := i) size rate hc (Ioo_subset_Icc_self hx)
    obtain ⟨ha,hq,hz⟩ := f.identify hx (cut hd lim)
    subst Z
    apply (residual_iff (volume S i) hx hq ha).mp
    exact VanishesAbove.limit t (hc.comp hd) hk
      (residual_limit (t := fun j => sample S i ((c ∘ d) j) (k j))
        (volume S i) hη w.node w.a w.p w.z)
  · intro t
    apply from_cells
    intro c k hc hk
    obtain ⟨d,hd,x,hx,A,Q,Z,w,f⟩ := at_cells (i := i) size rate hc hk
    refine ⟨d,hd,residual fam.lo fam.hi (v S i) η s C ⟨x,A,Q,Z⟩,?_,
      residual_limit (t := fun j => sample S i ((c ∘ d) j) ((k ∘ d) j))
        (volume S i) hη w.node w.a w.p w.z⟩
    by_cases zero : x = fam.lo ∨ x = fam.hi ∨ A = 0 ∨ Q = 0
    · exact le_of_eq (residual_zero zero)
    push_neg at zero
    have m : x ∈ Ioo fam.lo fam.hi :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm zero.1),lt_of_le_of_ne hx.2 zero.2.1⟩
    have ap : 0 < A := lt_of_le_of_ne (ge_of_tendsto' f.ta
      fun j => (a_pos S hx i _).le) (Ne.symm zero.2.2.1)
    have qp : 0 < Q := lt_of_le_of_ne (ge_of_tendsto' f.tp
      fun j => p_nonneg S flux hx i _) (Ne.symm zero.2.2.2)
    obtain ⟨H,eq,lim⟩ := f.limits m ap qp
    have u := t x m (c ∘ d) (hc.comp hd) _ _ _ lim
    have y := (residual_iff (volume S i) m qp eq).mpr u
    rwa [div_mul_cancel₀ Z (mul_pos ap qp).ne'] at y

theorem twist_iff (size : PartitionSize S) (rate : CouplingRate S) :
    Twist S ↔ TwistBound S := by
  constructor
  · intro t i x hx ε hε
    by_contra bad
    obtain ⟨c,hc,b⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    obtain ⟨d,k,hd,hk,A,Q,Z,w,f⟩ := at_point (i := i) size rate hc hx
    have upper := (t i).limit (hc.comp hd) hk (w.p.sub w.a)
    have lower : ε ≤ Q-A := by
      refine ge_of_tendsto' (f.tp.sub f.ta) fun j => ?_
      rw [a_eq S hx,p_eq S hx]
      exact (le_sub_iff_add_le'.mpr (not_le.mp (b (d j))).le)
    exact not_le_of_gt hε (lower.trans upper)
  · intro t i
    apply from_cells
    intro c k hc hk
    obtain ⟨d,hd,x,hx,A,Q,Z,w,f⟩ := at_cells (i := i) size rate hc hk
    refine ⟨d,hd,Q-A,?_,w.p.sub w.a⟩
    by_contra! pos
    have good := (hc.comp hd).tendsto_atTop.eventually (t i x hx ((Q-A)/2) (half_pos pos))
    obtain ⟨j,l,u⟩ := (good.and ((f.tp.sub f.ta).eventually (Ioi_mem_nhds (half_lt_self pos)))).exists
    change (Q-A)/2 < p S i ((c ∘ d) j) x - a S i ((c ∘ d) j) x at u
    rw [p_eq S hx,a_eq S hx] at u
    exact not_le_of_gt u (sub_le_iff_le_add'.mpr l)

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.test_iff
#print axioms SectorGap.EnergyGrid.twist_iff
