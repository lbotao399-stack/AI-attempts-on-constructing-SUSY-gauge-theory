import SectorGap.DipoleNames

/-!
# The exact half multiplet and spin test on a reconstructed mixture

Only the representation comparison is used from the frame. The
variation of R gives the dimension bound needed for the spin test
before any use of the spin law.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.NameList
open Recon.Quarter
namespace SectorGap.Dipole

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {n : Names}

theorem recover_half (B : Built S G o M) (h : HasNames n M) (d : Action.NameDims n)
    (f : ChargeSquare.RotationData M.T) (u : fits o n M) :
    ∃ (a : ℝ) (z : ℂ), Action.HalfT (Action.withNumbers M.T a z 0) := by
  obtain ⟨x,⟨a,p⟩,z,q⟩ := u
  obtain ⟨_,k,l,e⟩ := (named_fixed B h).mp x
  obtain ⟨r,t⟩ := (named_trace h z).mp q
  obtain ⟨m,v,_⟩ := Action.dims_of_names B h d
  have up : M.T.dim 6 ≤ M.T.dim 7 := B.spaces.dim_mono (by decide)
  have ph := scalar_all B.rotations f (up m.1) k
  have ax := axial_all B.rotations f (fun μ => up (v μ)) l
  exact ⟨a,z,ph,fun A C => (axial_formula M.T (A,C)).mp (ax _),e,r,t,(named_stress B h a).mp p⟩

theorem recover_spin (B : Built S G o M) (h : HasNames n M) (d : Action.NameDims n)
    (f : ChargeSquare.RotationData M.T) (u : fits o n M) : ∀ g, matchesAt M.T g := by
  obtain ⟨_,_,half⟩ := recover_half B h d f u
  obtain ⟨k1,k2,k3⟩ := Action.dims_of_names B h d
  exact generate _ B.rotations f (J_dim_of_half half k1.2 k2 k3) ((named_fixed B h).mp u.1).1

theorem necessary (B : Built S G o M) (h : HasNames n M)
    (spin : ∀ g, matchesAt M.T g)
    (half : ∃ (a : ℝ) (z : ℂ), Action.HalfT (Action.withNumbers M.T a z 0)) : fits o n M := by
  obtain ⟨a,z,t⟩ := half
  refine ⟨(named_fixed B h).mpr ?_,⟨a,(named_stress B h a).mpr t.δbJ⟩,
    z,(named_trace h z).mpr ⟨t.δR,t.J_trace⟩⟩
  exact ⟨fun _ => spin _,fun _ => t.φ_scalar _,
    fun j => (axial_formula _ (planes j)).mpr (t.R_vector _ _),t.chiral⟩

variable {P : Programme} {E : Euclid P}

theorem both (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (d : Action.NameDims n) (fr : ChargeSquare.RotationComparison P) :
    CurrentSpinHalf P ∧ Action.HalfMultiplet P ↔
      ∀ s, EnergyZero (P.limit s).T → fits (E.o s) n (P.limit s) := by
  have B := built l c ch
  constructor
  · rintro ⟨u,v⟩ s e
    exact necessary (B s) (named s) (fun g => (formula _ g).mpr (u s e _ _)) (v s e)
  intro u
  refine ⟨?_,fun s e => recover_half (B s) (named s) d (fr s e (B s).rotations) (u s e)⟩
  intro s e A C
  exact (formula _ (A,C)).mp
    (recover_spin (B s) (named s) d (fr s e (B s).rotations) (u s e) _)

end SectorGap.Dipole

#print axioms SectorGap.Dipole.recover_half
#print axioms SectorGap.Dipole.recover_spin
#print axioms SectorGap.Dipole.necessary
#print axioms SectorGap.Dipole.both
