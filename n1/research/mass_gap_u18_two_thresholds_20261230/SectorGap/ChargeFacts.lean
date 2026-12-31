import LatticeDag.Root

/-!
# The interface after the anomaly argument

The charge data used downstream require only the two nonvanishing
products. They are proved inside the application. The original
LatticeDag.ChargeLeaves is still sufficient. The multiplet assembly
is adapted from LatticeDag.Charges.currentMultiplet_of_leaves
(Claude, Hope7Happiness) with its use of anomaly_terms factored out.
-/

noncomputable section
open Complex GoT GoT.Theory LatticeGap LatticeDag

namespace SectorGap

def Nonvanishing (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    (P.limit s).T.rb • (P.limit s).T.F ≠ 0 ∧ (P.limit s).T.r • (P.limit s).T.Fb ≠ 0

structure ChargeFacts (P : Programme) : Prop where
  scale : Charges.ChargeScale P
  algebra : Charges.LabelAlgebra P
  spin : Charges.ChargeSpin P
  action : Charges.ChargeAction P
  chiral : Charges.ChiralLabels P
  variations : Charges.CurrentVariations P
  reflection : Charges.Reflection P
  terms : P.Tie → Charges.MirrorAnomaly P → Nonvanishing P

namespace ChargeFacts

variable {P : Programme}

theorem from_leaves (x : ChargeLeaves P) : ChargeFacts P :=
  ⟨x.scale, x.algebra, x.spin, x.action, x.chiral, x.variations, x.reflection,
    fun t m => Charges.anomaly_terms t m x.decay x.log⟩

end ChargeFacts

namespace UV

open LatticeDag.Charges

variable {P : Programme}

theorem anomaly (u : Nonvanishing P) : P.AnomalyNonzero := fun s e =>
  ⟨fun h => (u s e).2 (by rw [h, zero_smul]), fun h => (u s e).1 (by rw [h, zero_smul])⟩

theorem multiplet (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (sc : ChargeScale P) (cl : ChiralLabels P)
    (cv : CurrentVariations P) (re : Reflection P)
    (u : Nonvanishing P) : P.CurrentMultiplet := fun s e =>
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
    F_ne := fun h => (u s e).1 (by rw [h, smul_zero])
    Fb_ne := fun h => (u s e).2 (by rw [h, smul_zero])
    Θ_symm := d.2.2
    Θ_conserved := cc.2.2
    Θ_star := (re s e).Θ_star }

end UV
end SectorGap

#print axioms SectorGap.ChargeFacts.from_leaves
#print axioms SectorGap.UV.anomaly
#print axioms SectorGap.UV.multiplet
