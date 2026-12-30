import PhysicalSector.Closed
import PhysicalSector.PairLimit

/-! A fixed selection, its decomposition and its common field map. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open scoped InnerProductSpace Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}

def family (P : Programme) (s : Selection P.R) (d : Decomposition (P.limit s).T)
    (G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ) : Vacua where
  Λ := d.Λ
  μ := d.μ
  prob := d.prob
  T a := (d.F a).theory
  read _ := (P.limit s).read
  W a k V := G a k fun j => (P.limit s).read (V j)

theorem normalization (P : Programme) :
    P.VacuumNonzero ∧ ∀ i N (V : Fin 0 → Label) (f : Fin 0 → Test), P.R.corr i N V f = 1 :=
  ⟨LatticeMap.vacuumNonzero P, fun i N V f => corr_zero _ _ _ (LatticeMap.vacuumNonzero P i N) V f⟩

theorem limit (h : Inputs P E D X n o) (s : Selection P.R)
    (hl : LabelClauses (P.limit s).T) (ho : Operators (P.limit s).T)
    (null : P.NullFields) (d : Decomposition (P.limit s).T) (hd : Decomposes d) :
    ∃ G, IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) (family P s d G) := by
  have b := Recon.builtLattice P E (lattice_facts h) h.chosen s
  obtain ⟨G, cont, avg⟩ := continuation _ hl.spaces ho d hd
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨box, hb⟩ := s.limit
    refine ⟨box, fun k V f hf => ?_⟩
    obtain ⟨inner, outer⟩ := hb k V f hf
    obtain ⟨i, e⟩ := avg k _ _ (b.continues k V) f hf
    rw [b.euclidean k V f hf, ← e] at outer
    exact ⟨inner, i, outer⟩
  · exact cont.mono fun _ c k V => c k _
  · exact Eventually.of_forall fun _ => b.onto
  · exact Eventually.of_forall fun _ => b.dim
  · exact ⟨(E.o s).star, Eventually.of_forall fun _ => b.star⟩
  · exact fun V => hd.bounded ((P.limit s).read V)
  · exact Eventually.of_forall fun _ => null s

/-- Coefficients, the square and all chiral pairs refer to one sector. -/
structure Reading (T : Theory) (ξ w : ℂ) : Prop where
  nonzero : w ≠ 0
  square : w^2 = ξ
  value : ∀ f : Test, ⟪(T.Ω : T.H), (T.field T.φ f T.Ω : T.H)⟫_ℂ = w * ∫ x, f x
  pair : ∀ f g : Test,
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ =
      ξ * (∫ x, f x) * ∫ x, g x

theorem reading {T : Theory} (hl : LabelClauses T) (ho : Operators T) (hu : VacuumUnique T)
    {S : T.ShortDistance 6 6} {ξ : ℂ} (r : RingAt T S ξ) (ne : ξ ≠ 0) :
    ∃ w, Reading T ξ w := by
  have p := VS.pre hl ho hu
  obtain ⟨w, hw, val⟩ := valueSquared _ hl ho hu S ξ r ne
  have e := VS.value_squared p S ξ r w val
  refine ⟨w, hw, e, val, fun f g => ?_⟩
  rw [← e]
  exact VS.chiral_pair p w val f g

theorem sectors (s : Selection P.R) (energy : EnergyZero (P.limit s).T)
    (hl : LabelClauses (P.limit s).T) (ho : Operators (P.limit s).T)
    (exp : P.Expansion) (fields : P.FieldsInSectors)
    (d : Decomposition (P.limit s).T) (hd : Decomposes d)
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ}
    (r : RingAt (P.limit s).T S ξ) (ne : ξ ≠ 0) :
    ∀ᵐ l ∂d.μ, SYM (d.F l).theory ∧ NoNumber (d.F l).theory ∧
      (∃ S' : (d.F l).theory.ShortDistance 6 6,
        S'.c = S.c ∧ S'.D = S.D ∧ RingAt (d.F l).theory S' ξ) ∧
      ∃ w, Reading (d.F l).theory ξ w := by
  have ae : ∀ᵐ l ∂d.μ, ∀ i j, Nonempty ((d.F l).theory.ShortDistance i j) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    obtain ⟨B⟩ := exp s energy i j
    exact (expansions _ hl.spaces hl.rotations ho d hd i j B).mono fun _ ⟨B', _⟩ => ⟨B'⟩
  filter_upwards [hd.operators, hd.unique, fields s energy d hd, ae,
    expansions _ hl.spaces hl.rotations ho d hd 6 6 S] with l op un fi ex ⟨S', hc, he⟩
  have hl' := hl.sector (d.F l)
  have r' := r.sector (d.F l) S' hc he
  obtain ⟨w, val⟩ := reading hl' op un r' ne
  exact ⟨sym_of_clauses hl' op un fi.2 ex ⟨S', r'.relation⟩ ⟨w, val.nonzero, val.value⟩,
    fi.1, ⟨S', hc, he, r'⟩, w, val⟩

#print axioms PhysicalSector.family
#print axioms PhysicalSector.normalization
#print axioms PhysicalSector.limit
#print axioms PhysicalSector.Reading
#print axioms PhysicalSector.reading
#print axioms PhysicalSector.sectors
end PhysicalSector
