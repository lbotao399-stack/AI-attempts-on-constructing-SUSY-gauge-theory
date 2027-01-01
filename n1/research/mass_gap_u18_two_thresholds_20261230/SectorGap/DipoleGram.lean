import SectorGap.AxisGram
import LatticeDag.Split.Separate

/-!
# A single reflected pair separates the physical labels

The left vector sits at Euclidean height one. The right vector
can move anywhere in the positive half space. These are point
vectors of the reconstructed mixture, before disintegration.
-/

noncomputable section
open scoped Topology ComplexConjugate InnerProductSpace
open Filter MeasureTheory Function GoT LatticeGap
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Split
namespace SectorGap.Dipole
open Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem two_order {x : Fin 2 → E4} (h : x 0 0 < x 1 0) :
    ∀ i j, i < j → x i 0 < x j 0 := by
  intro i j ij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  rwa [hi,hj]

theorem apart_at {x : Fin 2 → E4} (μ : Fin 4) (h : x 0 μ < x 1 μ) : Injective x := by
  intro a b e
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (congrArg (fun v : E4 => v μ) e) h.ne
  · exact absurd (congrArg (fun v : E4 => v μ) e) h.ne'
  · rfl

theorem one_later {y : E4} (h : 0 < y 0) : ![y] ∈ Recon.later 1 := by
  exact ⟨fun _ _ ij => by omega,fun i => by fin_cases i; exact h⟩

theorem join (y : E4) :
    Fin.append (fun j : Fin 1 => fun μ => conj (euclid ![timePoint 1] j.rev μ))
      (euclid ![y]) = euclid ![timePoint (-1),y] := by
  funext j
  fin_cases j <;> funext μ <;> fin_cases μ <;>
    simp [euclid,timePoint,Fin.append,Fin.rev,Fin.addCases]

theorem vectors (B : Built S G o M) (r : ReflectionClauses S G o) :
    ∃ A : Label → E4 → M.T.H, ∀ V W y, 0 < y 0 →
      ⟪A (o.star V) (timePoint 1), A W y⟫_ℂ = G 2 ![timePoint (-1),y] ![V,W] := by
  have core := Recon.Core.of_fields B.fields B.relativity.spectrum
  obtain ⟨κ,hκ⟩ := Recon.heatExists
  obtain ⟨A,hA,_⟩ := Recon.allPointVectors M.T core κ hκ
  have hz := Recon.euclid_memP (one_later (y := timePoint 1) (by simp [timePoint]))
  refine ⟨fun V y => (A 1 ![M.read V] (euclid ![y]) : M.T.H),?_⟩
  intro V W y hy
  have gram := Recon.pointPairing M.T core κ hκ A hA (AxisTest.lift B) (AxisTest.lift_cont B)
    1 1 ![M.read (o.star V)] ![M.read W] _ hz _ (Recon.euclid_memP (one_later hy))
  have p : Fin.append (fun j : Fin 1 => M.T.star (![M.read (o.star V)] j.rev)) ![M.read W] =
      (fun j => M.read (![V,W] j)) := by
    funext i
    fin_cases i <;> simp [Fin.append,Fin.rev,Fin.addCases,B.star]
    exact (null_iff B _ _).mp (r.star_star V)
  rw [p,join] at gram
  have h : (![timePoint (-1),y] : Fin 2 → E4) 0 0 < (![timePoint (-1),y] : Fin 2 → E4) 1 0 := by
    change timePoint (-1) 0 < y 0
    simpa [timePoint] using lt_trans (by norm_num : (-1:ℝ) < 0) hy
  refine gram.trans ?_
  rw [AxisTest.lift,B.value _ _ _ (two_order h)]
  exact kernel_read B (apart_at 0 h) _

end SectorGap.Dipole

#print axioms SectorGap.Dipole.two_order
#print axioms SectorGap.Dipole.apart_at
#print axioms SectorGap.Dipole.one_later
#print axioms SectorGap.Dipole.join
#print axioms SectorGap.Dipole.vectors
