import Recon.Compose.QuarterSpin

/-! It suffices to fix three specified lifts for a scalar of dimension at most seven halves. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
namespace MassScalar

variable {T : Theory}

def fixed (T : Theory) (v : T.L) : Subgroup (SL2 × SL2) where
  carrier := {g | T.rot g v = v}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change T.rot a v = v at ha
    change T.rot b v = v at hb
    change T.rot (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change T.rot a v = v at ha
    change T.rot a⁻¹ v = v
    calc
      _ = T.rot a⁻¹ (T.rot a v) := congrArg (T.rot a⁻¹) ha.symm
      _ = v := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem three_lifts {F : Frame freeM T} (fr : F.Free3) (ro : LabelRotations T)
    {v : T.L} (dim : v ∈ T.dim 7)
    {a b c : SL2 × SL2} (u : IsLift 3 2 a) (w : IsLift 1 0 b) (z : IsLift 3 0 c)
    (ha : T.rot a v = v) (hb : T.rot b v = v) (hc : T.rot c v = v)
    (g : SL2 × SL2) : T.rot g v = v := by
  have torus (l r) : (Sl2.dg l, Sl2.dg r) ∈ fixed T v := by
    rw [lift_a u] at ha
    rw [lift_b w] at hb
    change T.rot (Sl2.dg l, Sl2.dg r) v = v
    simpa using weight_of_frame fr ro dim (l := 0) (r := 0) (by decide)
      (by simpa using ha) (by simpa using hb) l r
  exact gen_top torus (lift_c z).1 (lift_c z).2 hc g

end MassScalar

#print axioms MassScalar.three_lifts
