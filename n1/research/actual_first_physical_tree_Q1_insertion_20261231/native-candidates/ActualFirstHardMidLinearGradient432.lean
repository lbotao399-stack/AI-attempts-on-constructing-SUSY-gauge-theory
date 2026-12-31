import Paper.Wilson

/-! Literal first hard physical 2-link linear response carries
raw hard fine gradients and harmonic constants to actual MID
root gradients and doubled harmonic constants. All coordinates
use the original Paper.fineSite=2x+1 and both true stored links;
no independent MID field or shifted even-cell parent. -/
noncomputable section
namespace Step17Source.Occupied.Marked
variable {N:ℕ+}

abbrev ActualPhysicalFlatPotential432 (N:ℕ+):=
  ((Paper.Lattice N×Fin 4)×Fin 3)→ℝ

def actualPhysicalGradient432 {K:ℕ+}
    (φ:Paper.Lattice K→Fin 3→ℝ):ActualPhysicalFlatPotential432 K:=
  fun e=>φ (e.1.1+Paper.unitStep e.1.2) e.2-φ e.1.1 e.2

def actualPhysicalHarmonic432 {K:ℕ+}
    (c:Fin 4→Fin 3→ℝ):ActualPhysicalFlatPotential432 K:=
  fun e=>c e.1.2 e.2

/-- Physical raw hard links selected by one centered MID endpoint.
The shift δ is the true actualCenteredFineShift N L cutF in the
first source; allowing an arbitrary shift proves the exact identity
without introducing a new numerical chart. -/
def actualFirstHardMidLinearRead432 (δ:Paper.Lattice N)
    (A:ActualPhysicalFlatPotential432 (N*2)):ActualPhysicalFlatPotential432 N:=
  fun e=>let x:=Paper.fineSite (e.1.1+δ)
    A ((x,e.1.2),e.2)+A ((x+Paper.unitStep e.1.2,e.1.2),e.2)

/-- Actual phi at the physical odd hard roots, with the true same
center translation used by the transfer. -/
def actualHardRootPotential432 (δ:Paper.Lattice N)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ):Paper.Lattice N→Fin 3→ℝ:=
  fun x=>φ (Paper.fineSite (x+δ))

theorem actualFirstHardMidLinear_gradient432 (δ:Paper.Lattice N)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ):
    actualFirstHardMidLinearRead432 δ (actualPhysicalGradient432 φ)=
      actualPhysicalGradient432 (actualHardRootPotential432 δ φ):=by
  funext e
  have he:Paper.fineSite ((e.1.1+Paper.unitStep e.1.2)+δ)=
      Paper.fineSite (e.1.1+δ)+Paper.unitStep e.1.2+Paper.unitStep e.1.2:=by
    rw [add_right_comm,Paper.site_twice]
  simp only [actualFirstHardMidLinearRead432,actualPhysicalGradient432,actualHardRootPotential432,he]
  ring

theorem actualFirstHardMidLinear_harmonic432 (δ:Paper.Lattice N)
    (c:Fin 4→Fin 3→ℝ):
    actualFirstHardMidLinearRead432 δ
      (actualPhysicalHarmonic432 (K:=N*2) c)=
      actualPhysicalHarmonic432 (K:=N) (fun μ k=>2*c μ k):=by
  funext e
  unfold actualFirstHardMidLinearRead432 actualPhysicalHarmonic432
  ring

theorem actualFirstHardMidLinear_add432 (δ:Paper.Lattice N)
    (A B:ActualPhysicalFlatPotential432 (N*2)):
    actualFirstHardMidLinearRead432 δ (A+B)=
      actualFirstHardMidLinearRead432 δ A+actualFirstHardMidLinearRead432 δ B:=by
  funext e
  simp only [actualFirstHardMidLinearRead432,Pi.add_apply]
  ring

/-- Exact physical closed-cochain decomposition transported to MID.
The gradient sign is dφ=φ(end)-φ(start), consistent with original
compiled rootedBondGradient. True harmonic response doubles. -/
theorem actualFirstHardMidLinear_flat432 (δ:Paper.Lattice N)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 4→Fin 3→ℝ):
    actualFirstHardMidLinearRead432 δ
      (actualPhysicalGradient432 φ+actualPhysicalHarmonic432 c)=
      actualPhysicalGradient432 (actualHardRootPotential432 δ φ)+
      actualPhysicalHarmonic432 (fun μ k=>2*c μ k):=by
  rw [actualFirstHardMidLinear_add432,actualFirstHardMidLinear_gradient432,
    actualFirstHardMidLinear_harmonic432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHardMidLinear_gradient432
#print axioms Step17Source.Occupied.Marked.actualFirstHardMidLinear_harmonic432
#print axioms Step17Source.Occupied.Marked.actualFirstHardMidLinear_flat432
