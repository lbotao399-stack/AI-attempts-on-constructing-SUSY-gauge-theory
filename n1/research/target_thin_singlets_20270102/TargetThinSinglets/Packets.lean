import TargetThinSinglets.Deposit

/-! Fixed patched words and separation in the original geometry. -/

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
def patched (X : RawArray p K F) {m : ℕ} {hp : 0 < p m} {hh : 0 < h}
    (v : Fin j → Tag hp hh) : Word X.R :=
  List.ofFn fun i => (axis X (v i).1, patch hp hh (v i).2)

def apart {hd : 0 < d} {hh : 0 < h} (v : Fin j → Tag hd hh) : Prop :=
  ∀ i k, i < k → ((v i).2.val,(v k).2.val) ∈ farPairs hd hh

theorem apart_separate (X : RawArray p K F) {m : ℕ} {hp : 0 < p m} {hh : 0 < h}
    {v : Fin j → Tag hp hh} (hv : apart v) :
    Separate (p m) (patched X v) := by
  refine ⟨h, hh, ?_, ?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact patch_support hp hh _
  · exact List.pairwise_ofFn.mpr fun i k hik _ hx _ hy => far_patches hp hh (hv i k hik) hx hy

theorem patched_read (X : RawArray p K F) (hc : IsCutoff c)
    {m : ℕ} {hp : 0 < p m} {hh : 0 < h} (v : Fin j → Tag hp hh)
    (n : ℕ) (hz : Blocks (F m n)) :
    X.value c β' m n (patched X v) =
      TargetCenteredSusceptibility.read (K m n) (β' m n) c hc
        (List.ofFn fun i => deposit (K m n) (p m / K m n) (F m n) (v i)).prod := by
  rw [read_eq]
  simp only [RawArray.value, patched, List.map_ofFn, Function.comp_def, axis,
    pack_site X hp hh n hz, deposit]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.patched
#print axioms TargetThinSinglets.apart
#print axioms TargetThinSinglets.apart_separate
#print axioms TargetThinSinglets.patched_read
