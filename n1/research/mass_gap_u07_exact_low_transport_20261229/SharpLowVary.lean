import XuGap.SharpLowCertificate
import XuGap.SharpLowBorel

/-!
# Borel spectral reads for every self-adjoint input

Neither the eigenbasis nor the eigenvalue enumeration is required
to be a measurable function of the original data.
-/

noncomputable section
open LinearMap Set
namespace XuGap.SharpLow

variable {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (b : Ω → OrthonormalBasis ι ℂ E) (e : Ω → ι → ℝ)
    {A : Ω → E →ₗ[ℂ] E} (ha : ∀ ω, (A ω).IsSymmetric)
    (he : ∀ ω i, A ω (b ω i) = (e ω i : ℂ) • b ω i)

include ha he in
theorem Borel.spectral {f : ℝ → ℝ}
    (hf : IsClosed {p : ℝ × ℝ | f p.1 = p.2}) (hm : Borel A) :
    Borel (fun ω => multiplier (b ω) (e ω) f) := by
  haveI := operator_proper E E
  unfold Borel at *
  refine graph_read hm (Witness (ι := ι) f) (witness_closed f hf) ?_
  exact fun ω => witness_iff f (b ω) (e ω) (ha ω) (he ω)

#print axioms XuGap.SharpLow.Borel.spectral

end XuGap.SharpLow
