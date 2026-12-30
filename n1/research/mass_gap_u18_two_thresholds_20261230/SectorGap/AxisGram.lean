import SectorGap.AxisLift
import Recon.Proof.Swap

/-!
# Reflection at one positive Euclidean height

Take only the one-point vectors in the pairing identity. Their Gram
matrix gives the ordered kernel at reflected labels. Involution on
the labels turns Hermitian symmetry into the required exchange.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open scoped ComplexConjugate InnerProductSpace
open Point LatticeDag.Xi LatticeDag.FieldNodes Recon

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem star_star (B : Built S G o M) (h : ReflectionClauses S G o) (V : M.T.L) :
    M.T.star (M.T.star V) = V := by
  obtain ⟨X,rfl⟩ := B.onto V
  rw [B.star,B.star]
  exact (null_iff B _ _).mp (h.star_star _)

theorem one_reflected (t : ℝ) :
    Fin.append (fun j : Fin 1 => fun μ => conj (euclid ![timePoint t] j.rev μ))
      (euclid ![timePoint t]) = euclid (axis (-t) t) := by
  funext j
  fin_cases j <;> funext μ <;> fin_cases μ <;>
    simp [euclid,axis,timePoint,Fin.append,Fin.rev,Fin.addCases]

theorem inner_form (B : Built S G o M) (cl : Clauses M.T (kernelOf G M B.onto))
    {d : ℝ} (hd : 0 < d) :
    ∃ A : M.T.L → M.T.H, ∀ V W, ⟪A V, A W⟫_ℂ =
      entry (kernelOf G M B.onto) d (M.T.star V) W := by
  have core := Recon.Core.of_fields B.fields B.relativity.spectrum
  obtain ⟨κ,hκ⟩ := Recon.heatExists
  obtain ⟨A,hA,_⟩ := Recon.allPointVectors M.T core κ hκ
  have h : ![timePoint (d/2)] ∈ later 1 := by
    refine ⟨fun i j e => ?_,fun i => ?_⟩
    · omega
    · fin_cases i
      simpa [timePoint] using half_pos hd
  have hz := Recon.euclid_memP h
  refine ⟨fun V => (A 1 ![V] (euclid ![timePoint (d/2)]) : M.T.H),fun V W => ?_⟩
  have gram := Recon.pointPairing M.T core κ hκ A hA (lift B) (lift_cont B)
    1 1 ![V] ![W] _ hz _ hz
  have p : Fin.append (fun j : Fin 1 => M.T.star (![V] j.rev)) ![W] = ![M.T.star V,W] := by
    funext i
    fin_cases i <;> simp [Fin.append,Fin.rev,Fin.addCases]
  rw [p,one_reflected] at gram
  exact gram.trans (centered_value B cl hd _ _)

theorem reflect (B : Built S G o M) (cl : Clauses M.T (kernelOf G M B.onto))
    (r : ReflectionClauses S G o) {d : ℝ} (hd : 0 < d) (V W : M.T.L) :
    conj (entry (kernelOf G M B.onto) d V W) =
      entry (kernelOf G M B.onto) d (M.T.star W) (M.T.star V) := by
  obtain ⟨A,h⟩ := inner_form B cl hd
  have e := h (M.T.star V) W
  rw [star_star B r] at e
  rw [← e,inner_conj_symm, h]

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.star_star
#print axioms SectorGap.AxisTest.one_reflected
#print axioms SectorGap.AxisTest.inner_form
#print axioms SectorGap.AxisTest.reflect
