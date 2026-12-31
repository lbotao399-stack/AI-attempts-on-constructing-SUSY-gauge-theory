import SparseRunning.Witness

/-! Only the impossibility of simultaneous cancellation enters the two anomaly conclusions. The multiplet assembly follows LatticeDag.Charges.currentMultiplet_of_leaves. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit
open Complex Matrix
namespace SparseRunning

variable {P : Programme}

theorem both (mi : MirrorAnomaly P) (non : NoTraceCancellation P)
    (s) (e : EnergyZero (P.limit s).T) :
    (P.limit s).T.rb • (P.limit s).T.F ≠ 0 ∧ (P.limit s).T.r • (P.limit s).T.Fb ≠ 0 :=
  ⟨fun h => non s e ⟨h, (mi s e).1 h⟩, fun h => non s e ⟨(mi s e).2 h, h⟩⟩

theorem anomaly (mi : MirrorAnomaly P) (non : NoTraceCancellation P) :
    P.AnomalyNonzero := fun s e =>
  ⟨fun h => (both mi non s e).2 (by rw [h, zero_smul]),
   fun h => (both mi non s e).1 (by rw [h, zero_smul])⟩

theorem multiplet (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (sc : ChargeScale P) (cl : ChiralLabels P)
    (cv : CurrentVariations P) (re : Reflection P)
    (mi : MirrorAnomaly P) (non : NoTraceCancellation P) : P.CurrentMultiplet := fun s e =>
  have a0 : ((P.limit s).T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sc s e).a_pos.ne'
  have d := TraceBalance.derive (seed_of_leaves fo gl lo su inj cl cv s e) (spinData_of_leaves su cv s e)
  have cc := conserved_of_leaves fo gl lo su inj cl cv s e
  have j := J_dim (sc s e).δ_dim (cl s e).φ_dim (cl s e).R_dim (cv s e).δR (cv s e).δbR
  { φ_dim := (cl s e).φ_dim
    R_dim := (cl s e).R_dim
    J_dim := j
    Θ_dim := Θ_dim a0 (fo s).1.der_dim (sc s e).δ_dim (cl s e).R_dim (fun μ α => (j μ α).1) (cv s e).δbJ
    φ_scalar := (cl s e).φ_scalar
    R_vector := (cl s e).R_vector
    chiral := (cl s e).chiral
    φ_star := (re s e).φ_star
    J_star := (re s e).J_star
    δR := (cv s e).δR
    δbR := (cv s e).δbR
    J_trace := (cv s e).J_trace
    Jb_trace := (cv s e).Jb_trace
    δbJ := (cv s e).δbJ
    δJb := (cv s e).δJb
    trace := d.1
    trace_mirror := d.2.1
    F_ne := fun h => (both mi non s e).1 (by rw [h, smul_zero])
    Fb_ne := fun h => (both mi non s e).2 (by rw [h, smul_zero])
    Θ_symm := d.2.2
    Θ_conserved := cc.2.2
    Θ_star := (re s e).Θ_star }

end SparseRunning

#print axioms SparseRunning.both
#print axioms SparseRunning.anomaly
#print axioms SparseRunning.multiplet
