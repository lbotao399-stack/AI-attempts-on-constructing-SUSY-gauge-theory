import PhysicalSector.Construction
import LatticeOpen.Massless
import PhysicalSector.SmallVacuum

/-! At exact mass zero there is only one contact estimate on A.
Match the auxiliary P to a box of the original family at the same
spacing and bare coupling. -/
noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
namespace PhysicalSector

variable {P : Programme} {fam : CouplingFamily} {u : Bare fam}

/-- Choose the identical ordered data at mass zero. The agreement of
the plain coefficients is already in the definition of the auxiliary. -/
structure FixedWords (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  zero : P.tr.Massless
  ordered : o.R = o.R0
  scalar : o.z = o.z0
  renorm : OneMap.Renorm X D
  list : ListConditions n
  contact : Ordered.ContactIsLower (tr := BoundsSplit.massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0
  reflection : Ordered.ReflectionPositiveO (o.notes D)
  many : Ordered.ManyFieldsO (o.notes D)
  rotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  flux : Energy.FluxFormulaHalf D n
  ward : Ordered.WardBesideHalf P o.R n
  periodic : PeriodicEstimate X

theorem FixedWords.words {op : Selection P.R → Moves} {D : Notes P.tr} {X : Xi.Auxiliary P}
    {n : Names} {o : Ordered.Fields P} (a : FixedWords P op D X n o) (pair : PairWindows X) :
    WordData P op D X n o := by
  have e := a.renorm.atZero
  rw [X.R0_massless a.zero] at e
  have m : LatticeOpen.Massless P D o := ⟨a.zero, e, a.ordered, a.scalar⟩
  exact ⟨a.renorm, a.list, m.contact a.contact, a.reflection, a.many, m.massComparison,
    a.rotation, a.flux, a.ward, pair, a.periodic⟩

theorem fixed_pair {j l k K : ℕ} {C₁ : ℝ} {X : Xi.Auxiliary P}
    {c : ℕ → ℕ} {w v : ℕ → ℕ → ℝ}
    (lat : Energy.Lattices fam j l) (h : Prices u l K C₁)
    (spacing : ∀ N, P.tr.a N = (fam.tr fam.lo).a (c N))
    (m : SmallMatch X w u c k) (bound : Marked X w v)
    (low : ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ v i N) :
    LatticeDag.Xi.TwistedPair X := by
  obtain ⟨b, hb, ok⟩ := low
  obtain ⟨_, B, _, hB, vac⟩ := marked_bounds lat spacing h m
  exact marked_pair hb hB ok (vac.mono fun _ hi => hi.mono fun _ hN => hN.2) bound

#print axioms PhysicalSector.FixedWords
#print axioms PhysicalSector.FixedWords.words
#print axioms PhysicalSector.fixed_pair
end PhysicalSector
