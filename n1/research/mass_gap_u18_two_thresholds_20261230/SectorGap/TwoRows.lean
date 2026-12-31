import SectorGap.Two
import SectorGap.PointDistances
import SectorGap.PointTransfer
import SectorGap.MicroBridge
import SectorGap.MicroUse

/-!
# From two mixed insertions to all four running matrices

The expansion compares the uncentered functions. Subtract the
one-point factors afterwards, separately in each sector.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
    {D : Decomposition M.T} {Y : D.Λ → Family M.T.L}

theorem Steps.row (w : Steps (Profiles.evaluate G))
    (fp : Sectors.FieldAtPoint) (pc : Sectors.ProductsConverge) (loc : Sectors.Localization)
    (B : Built S G o M) (ops : Operators M.T) (core : Micro.Pairs M.T)
    (hD : Decomposes D) (laws : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    (i : Index) :
    ∀ᵐ a ∂D.μ, Tendsto (fun q => read M (Y a) w.V i (w.r q) (w.s q))
      atTop (𝓝 (target w.L i)) := by
  let V := M.read (w.V i.2.1)
  let W := M.read (w.V i.2.2)
  have dim (j) : M.read (w.V j) ∈ M.T.dim 6 := by
    rw [B.dim 6]
    exact Submodule.mem_map_of_mem (w.dim j)
  have est := core (Turn.back M.T V) (Turn.back_mem B.rotations (dim i.2.1))
    (Turn.back M.T W) (Turn.back_mem B.rotations (dim i.2.2))
  have pair_eq : M.read ∘ pair w.V i = ![V,W] := by
    funext j
    fin_cases j <;> rfl
  have mix : Continues M.T ![V,W] (M.W 2 (pair w.V i)) := by
    rw [← pair_eq]
    exact B.continues _ _
  have sec : ∀ᵐ a ∂D.μ, Continues (D.F a).theory ![V,W]
      (Y a 2 (M.read ∘ pair w.V i)) := by
    rw [pair_eq]
    exact laws.mono fun _ h => h _ _
  have l (q) := later_time (w.small_r q).1 (w.small_s q).1 i.1
  refine Micro.transfer fp pc loc ops B.spaces B.rotations hD est
    (u := fun q => start (w.r q) i.1) (v := fun q => finish (w.r q) (w.s q) i.1)
    (w := fun q => coefficient i (w.r q) (w.s q))
    (Y := fun a => Y a 2 (M.read ∘ pair w.V i))
    l (w.toScales.gap_limit i.1) (w.toScales.coefficient_gap i) mix sec ?_
  refine (w.rows i).congr fun q => ?_
  exact congrArg (coefficient i (w.r q) (w.s q) * ·)
    (B.value 2 (pair w.V i) (locations i (w.r q) (w.s q)) (axis_order (l q))).symm

theorem Steps.sectors (w : Steps (Profiles.evaluate G))
    (v : VacuaLeaves) (B : Built S G o M) (ops : Operators M.T) (core : Micro.Pairs M.T)
    (hD : Decomposes D) (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (Y a k V)) :
    ∀ᵐ a ∂D.μ, LogRunning (D.F a).theory := by
  have t := ae_all_iff.mpr
    (w.row v.point v.products v.localization B ops core hD (Y := Y) (laws.mono fun _ h => h.2))
  filter_upwards [laws,t] with a ha ht
  exact w.toScales.transfer B (D.F a) ha.1 (Y a) ha.2 strictMono_id ht

end SectorGap.Point

#print axioms SectorGap.Point.Steps.row
#print axioms SectorGap.Point.Steps.sectors
