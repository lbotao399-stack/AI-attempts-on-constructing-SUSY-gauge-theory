import XuGap.WardJet

/-! # An explicit first jet of the entire measurement -/

noncomputable section
namespace XuGap.Measured.Frame

variable {R E X I J : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup X] (P : Frame R X E)
    (f r : I → X) (n : I → I → R) (df dr : I → X) (dn : I → I → R)

/-- Here the first component of x is the word and the second its derivative.
Both are measured by the same ordered linear entries and shared births. -/
def jetPacket (l : List I) (x : Jet E) : Jet E :=
  packet (fun i => Jet.lift (P.entry f r i) (P.entry df dr i))
    (fun i j => ((P.joint f r n i j, P.dotJoint f r df dr dn i j) : DualNumber R)) l x

theorem jet_value (l : List I) (x : Jet E) :
    Jet.value (P.jetPacket f r n df dr dn l x) =
      packet (P.entry f r) (P.joint f r n) l (Jet.value x) :=
  (Jet.flow R E).value_packet (fun i => Jet.lift (P.entry f r i) (P.entry df dr i))
    (P.entry f r) (fun i j => ((P.joint f r n i j,P.dotJoint f r df dr dn i j) : DualNumber R))
    (fun _ _ => rfl) x l

def gaugeJet (force : R) (L : E →ₗ[R] E) (x : Jet E) : E :=
  Jet.dot x + force • Jet.value x + L (Jet.value x)

theorem jet_action [Module R X] (h : P.Linear) (force : R)
    (s : Finset J) (a : J → R) (u v : J → X) (w : I → X)
    (hw : ∀ i, P.drift s a u v (f i) = w i) (x : Jet E) (l : List I) :
    gaugeJet force (P.rotation s a u v) (P.jetPacket f r n df dr dn l x) =
      packet (P.entry f r) (P.joint f r n) l (gaugeJet force (P.rotation s a u v) x) +
      shuffle (packet (P.entry f r) (P.joint f r n))
        (variation (P.entry df (fun i => dr i + w i)) (P.gaugePair f r df w dn) (Jet.value x)) l :=
  (Jet.flow R E).gauge_action P force s a u v
    (fun i => Jet.lift (P.entry f r i) (P.entry df dr i)) f r df dr w
    (fun i j => ((P.joint f r n i j,P.dotJoint f r df dr dn i j) : DualNumber R)) dn
    h hw (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) x l

#print axioms XuGap.Measured.Frame.jetPacket
#print axioms XuGap.Measured.Frame.jet_value
#print axioms XuGap.Measured.Frame.gaugeJet
#print axioms XuGap.Measured.Frame.jet_action

end XuGap.Measured.Frame
