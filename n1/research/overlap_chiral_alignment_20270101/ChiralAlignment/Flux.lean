import ChiralAlignment.Read

/-! The dotted Ward flux on the original A sequence and its adjoint-name control use a common cutoff, period, shell and spectator word. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {n : Names} {s : Selection P.R}
  {q e : ℕ → ℕ} {ω : Word (P.limit s).T.L → ℂ}

theorem Probe.limit (w : Probe) (words : SeparatedWords P E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s))
    (named : HasNames n (P.limit s)) (zero : EnergyZero (P.limit s).T)
    (hq : StrictMono q) (he : StrictMono e) (hw : IsLimitA s q e ω)
    (ward : EuclideanWard P) (V : Label) :
    Tiny fun i N => w.flux n s V i N - w.read s ω ((P.limit s).T.δb 1 ((P.limit s).read V)) := by
  have z := (ward s B.onto zero q e ω hq he hw 1).2 ((P.limit s).read V)
    w.g w.F (rd s w.rest) (w.valid s) w.cut.1 w.cut.2 (by rw [tests_rd]; exact w.away)
  have h := LatticeDag.Split.Tiny.sum Finset.univ
    (F := fun μ i N => corrA P.R (s.p i) (s.c N) (w.word n V μ) - ω (rd s (w.word n V μ)))
    (fun μ _ => full_word words B hq he hw (w.separated n V μ))
  simp only [Finset.sum_sub_distrib, Probe.word, rd_cons, named.Jb, z] at h
  exact h

theorem Probe.detect (onto : Surjective (P.limit s).read) (L : Local (P.limit s).T ω)
    {V : (P.limit s).T.L} (v : V ≠ 0) : ∃ w : Probe, w.read s ω V ≠ 0 := by
  obtain ⟨g,l,h,ne⟩ := L.sep V v
  obtain ⟨r,rfl⟩ := lift_word onto l
  have u : SepA (g :: tests (rd s r)) := h
  rw [tests_rd] at u
  obtain ⟨F,c,d⟩ := WardLabels.cut_away u
  exact ⟨⟨g,F,r,u,c,d⟩,ne⟩

theorem Probe.linear (w : Probe) (L : Local (P.limit s).T ω)
    (V : (P.limit s).T.L) (a : ℂ) :
    w.read s ω (a • V) = a * w.read s ω V := WardLabels.w_smul L a (w.valid s)

theorem Probe.at_zero (w : Probe) (L : Local (P.limit s).T ω) :
    w.read s ω 0 = 0 := WardLabels.w_zero L (w.valid s)

end ChiralAlignment

#print axioms ChiralAlignment.Probe.limit
#print axioms ChiralAlignment.Probe.detect
#print axioms ChiralAlignment.Probe.linear
#print axioms ChiralAlignment.Probe.at_zero
