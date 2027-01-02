import TargetThinSinglets.Local
import TargetThinSinglets.Remainder

/-! Separate the assignment of spatial patches from that of the two fitted columns. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
open Classical
def weave (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    ((Fin j → Tile hd hh) × (Fin j → Bool)) ≃ (Fin j → Tag hd hh) where
  toFun t i := (t.2 i,t.1 i)
  invFun v := (fun i => (v i).2, fun i => (v i).1)
  left_inv _ := rfl
  right_inv _ := rfl

def packet (N : ℕ+) (a : ℝ) {hd : 0 < d} {hh : 0 < h}
    (t : Fin j → Tile hd hh) : Grassmann N :=
  (List.ofFn fun i => (a:ℂ)^4 • localMark N a (t i)).prod

theorem assembled (X : RawArray p K F) (hc : IsCutoff c)
    {m : ℕ} {hp : 0 < p m} {hh : 0 < h} (t : Fin j → Tile hp hh) (n : ℕ)
    (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) :
    ∑ u : Fin j → Bool, term X c β' r (weave hp hh j (t,u)) n =
      TargetCenteredSusceptibility.read (K m n) (β' m n) c hc
        (packet (K m n) (p m / K m n) t) := by
  have a := product_sum (fun (_ : Fin j) u => r n u / 2)
    (fun k (u : Bool) => deposit (K m n) (p m / K m n)
      (F m n) (hd := hp) (hh := hh) (u,t k))
  simp_rw [local_patch _ _ _ hr] at a
  rw [packet,a,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [term,patched_read X hc _ n hz,map_smul,smul_eq_mul]
  rfl

end
end TargetThinSinglets

#print axioms TargetThinSinglets.weave
#print axioms TargetThinSinglets.packet
#print axioms TargetThinSinglets.assembled
