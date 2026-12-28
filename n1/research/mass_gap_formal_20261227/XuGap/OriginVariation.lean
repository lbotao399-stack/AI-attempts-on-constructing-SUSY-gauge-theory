import XuGap.OriginCompression
import XuGap.TimelikeAlgebra
import XuGap.BandActions

/-!
# Extracting supersymmetry variations on the same spectral band

The two products are read separately. Each charge can move past the
outer projection on its own side, without a projection between fields.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {U : H →ₗ[ℂ] D}
    {a b : SpaceTest → Module.End ℂ D} {A B : H →L[ℂ] H}


variable [CompleteSpace H]

theorem OriginCompression.variation {q : Module.End ℂ D} {Q : H →L[ℂ] H}
    (h : OriginCompression U a A) (g : BandGenerator U q Q) (p : Bool) :
    OriginCompression U (fun f => rotatedAction q p (a f)) (bandAct Q p A) := by
  cases p
  · exact ((h.left g).sub (h.right g)).smul descentPhase
  · exact ((h.left g).add (h.right g)).smul descentPhase

variable (G : Superalgebra D) {P : ℝ → H →L[ℂ] H}
    (r : EnergyCut (G.P 0) P) {e : ℝ}

theorem Superalgebra.generatorQ (he : 0 ≤ e) (i : Fin 2) :
    BandGenerator (r.core he) (G.Q i) (G.bandQ r i e) := by
  rw [Superalgebra.bandQ,dif_pos he]
  constructor
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).1
  · intro x y
    have h : r.core he (G.cutBar r he i x) = G.bar i (r.core he x) :=
      Subtype.ext (G.preserve r he (r.core_fixed he x) i).2
    rw [G.cut_adjoint,h,G.adj_bar]

theorem Superalgebra.generatorBar (he : 0 ≤ e) (i : Fin 2) :
    BandGenerator (r.core he) (G.bar i) (G.bandBar r i e) := by
  rw [Superalgebra.bandBar,dif_pos he]
  constructor
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).2
  · intro x y
    have h : r.core he (G.cutQ r he i x) = G.Q i (r.core he x) :=
      Subtype.ext (G.preserve r he (r.core_fixed he x) i).1
    rw [← G.cut_adjoint,ContinuousLinearMap.adjoint_adjoint,h,G.adj]

#print axioms XuGap.OriginCompression.variation
#print axioms XuGap.Superalgebra.generatorQ
#print axioms XuGap.Superalgebra.generatorBar

end XuGap
