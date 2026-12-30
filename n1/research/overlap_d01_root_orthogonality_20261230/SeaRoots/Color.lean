import SeaRoots.Invariant

/-! The original signed matrix is scalar in color. Arbitrary complex amplitudes enter through one finite Hermitian pairing, including in the ordered read. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


variable {ι κ : Type*} (x : Site s.reference.geometry.n)
  (I : Finset ι) (J : Finset κ) (z : ι → ℂ) (b : κ → ℂ)
  (p : ι → Route x) (q : κ → Route x)

include hs in
theorem same_matrix (a c : Fin 3) :
    physical s (packet (x,a) I z p) (packet (x,c) J b q) =
      if a = c then physical s (packet (x,0) I z p) (packet (x,0) J b q) else 0 := by
  split
  · next e =>
      subst c
      rw [original hs,original hs,same_color hs x a]
  · next h =>
      exact ordered_zero hs (i:=(x,a)) (j:=(x,c))
        (fun he => h (congrArg Prod.snd he)) (packet_root _ _ _) (packet_root _ _ _)

include hs in
theorem color_pair (e d : Fin 3 → ℂ) :
    physical s (∑ a, e a • packet (x,a) I z p) (∑ a, d a • packet (x,a) J b q) =
    (∑ a, e a * star (d a)) * physical s (packet (x,0) I z p) (packet (x,0) J b q) := by
  have inj : Function.Injective (fun a : Fin 3 => (x,a)) := fun _ _ h => congrArg Prod.snd h
  rw [original hs,original hs,mixed_split hs Finset.univ inj
    (f:=fun a => e a • packet (x,a) I z p) (w:=fun a => d a • packet (x,a) J b q)
    (fun a => scale_cont _ (packet_cont _ _ _)) (fun a => scale_cont _ (packet_cont _ _ _))
    (fun a => scaled _ (packet_root _ _ _)) (fun a => scaled _ (packet_root _ _ _)),
    mul_neg,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by rw [mixed_scale,same_color hs x a])

#print axioms XuGap.SeaRoots.same_matrix
#print axioms XuGap.SeaRoots.color_pair

end XuGap.SeaRoots
