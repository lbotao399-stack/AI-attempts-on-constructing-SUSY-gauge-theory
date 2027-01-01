import MassScalar.Weights
import MassScalar.Positive
import LatticeDag.Split.Charges.List

/-! Scalar transformation on the candidate reconstructed theory, before imposing any multiplet equations. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
namespace MassScalar

variable {P : Programme} {E : Euclid P} {n : Names}

theorem read_action (l : LatticeRotations E) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {ρ σ : Fin 4} (h : ρ ≠ σ)
    {k : SL2 × SL2} (u : IsLift ρ σ k) (v : Label) :
    (P.limit s).T.rot k ((P.limit s).read v) = (P.limit s).read (lquarter ρ σ v) := by
  rw [B.rot]
  symm
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, B.ker]
  exact l.quarter s ρ σ h k u v

theorem phi_scalar (l : LatticeRotations E) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (d : n.φ ∈ Label.dim 6)
    {F : Frame freeM (P.limit s).T} (f : F.Free3) (g : SL2 × SL2) :
    (P.limit s).T.rot g (P.limit s).T.φ = (P.limit s).T.φ := by
  have dim : (P.limit s).T.φ ∈ (P.limit s).T.dim 7 := by
    apply (B.spaces.dim_mono (show 6 ≤ 7 by decide))
    rw [B.dim]
    exact ⟨_, d, (named s).φ⟩
  have fixed_at {ρ σ : Fin 4} (h : ρ ≠ σ) {κ : SL2 × SL2} (u : IsLift ρ σ κ) :
      (P.limit s).T.rot κ (P.limit s).T.φ = (P.limit s).T.φ := by
    rw [← (named s).φ, read_action l s B h u, plus_name k h]
  obtain ⟨a, ha⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨b, hb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨c, hc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  exact three_lifts f B.rotations dim ha hb hc (fixed_at (by decide) ha)
    (fixed_at (by decide) hb) (fixed_at (by decide) hc) g

end MassScalar

#print axioms MassScalar.read_action
#print axioms MassScalar.phi_scalar
