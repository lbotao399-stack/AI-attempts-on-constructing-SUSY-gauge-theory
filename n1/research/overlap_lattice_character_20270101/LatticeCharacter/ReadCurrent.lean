import LatticeCharacter.Quotient

/-! The original quarter character of both limit currents from the dimension bound in the limit alone. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry
open LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Action LatticeDag.Xi
open Recon.Quarter LatticeSymm
namespace LatticeCharacter

variable {P : Programme} {E : Euclid P} {s : Selection P.R} {n : Names}

theorem read_current (lr : LatticeRotations E) (t : QuarterCurrent n)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (a : HasNames n (P.limit s))
    (ch : Module.End ℂ (P.limit s).T.L)
    (hc : ∀ V, (P.limit s).read (lQuarter V) = ch ((P.limit s).read V))
    (μ : Fin 4) (i : Fin 2) (d : (P.limit s).T.J μ i ∈ (P.limit s).T.dim 7) :
    (P.limit s).read (lQuarter (n.J μ i)) = -Complex.I • (P.limit s).read (n.J μ i) := by
  rw [B.dim,← a.J] at d
  obtain ⟨V,hV,e⟩ := d
  have eq (u v : Label) (h : (P.limit s).read u = (P.limit s).read v) :
      (P.limit s).read (lQuarter u) = (P.limit s).read (lQuarter v) := by rw [hc,hc,h]
  obtain ⟨W,hW,o,h⟩ := odd_lift _ eq e (odd_current t μ i) hV
  rw [← eq _ _ h,low_odd hW o,map_smul,lift_respects lr B h,invert_current t,map_neg,
    smul_neg,neg_smul]

theorem read_mirror (m : MirrorNames n)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (e : (E.o s).star = ρ)
    (μ : Fin 4) (i : Fin 2)
    (j : (P.limit s).read (lQuarter (n.J μ i)) = -Complex.I • (P.limit s).read (n.J μ i)) :
    (P.limit s).read (lQuarter (n.Jb μ i)) = Complex.I • (P.limit s).read (n.Jb μ i) := by
  have k (V) : (P.limit s).read (ρ V) = (P.limit s).T.star ((P.limit s).read V) := by
    rw [B.star,e]
  have p : n.Jb μ i = -(sg μ • ρ (n.J μ i)) := by
    rw [m.J,smul_neg,neg_neg,smul_smul,sg_sq,one_smul]
  have q (V) : lQuarter (ρ V) = ρ (lQuarter V) := reflection _ _
  rw [p,map_neg,map_smul,q,map_neg,map_smul,map_neg,map_smul,k,k,j,map_smulₛₗ]
  simp only [map_neg,Complex.conj_I,neg_neg,smul_neg,smul_smul,mul_comm]

end LatticeCharacter

#print axioms LatticeCharacter.read_current
#print axioms LatticeCharacter.read_mirror
