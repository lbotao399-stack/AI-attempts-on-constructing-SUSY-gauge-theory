import SectorGap.E4
import XuGap.SpectralEnergy

/-!
# Lowering the threshold preserves every H1 conclusion

This works on the original joint spectral measure, including the
endpoint of the new interval. No inference from positivity on
individual test vectors is needed.
-/

noncomputable section
open scoped InnerProductSpace
open GoT XuGap

namespace SectorGap

theorem Terminal.down {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {e d : ℝ} (h : Terminal Z e) (hd : 0 < d) (de : d ≤ e) :
    Terminal Z d := by
  obtain ⟨he,ground,charges,hp,projection,range,support⟩ := h
  have k : J.HP d = 0 := by
    have q := J.cut_HP d e
    rw [min_eq_left de,hp,mul_zero] at q
    exact q.symm
  have same : J.cut d = J.cut e := by
    apply ContinuousLinearMap.ext
    intro v
    rw [J.cut_kernel hd.le v (by rw [k]; rfl),J.cut_kernel he.le v (by rw [hp]; rfl)]
  refine ⟨hd, ground, charges, k, same.symm ▸ projection, same.symm ▸ range, ?_⟩
  intro p q
  exact (support p q).imp_right fun a => ⟨a.1, (pow_le_pow_left₀ hd.le de 2).trans a.2⟩

theorem NativeWitness.down {T : Theory} {h : SYM T} {A : Continuum T}
    {e d : ℝ} (w : NativeWitness h A e) (hd : 0 < d) (de : d ≤ e) :
    NativeWitness h A d := by
  obtain ⟨_,g,c,hp,proj,r,s⟩ := w.terminal.down hd de
  refine ⟨w.normalized,w.decay,same_threshold h A.M hd r s,g,c,hp,?_,r,s,w.pin⟩
  intro v
  rw [proj,A.M.vacuum]

end SectorGap
#print axioms SectorGap.Terminal.down
#print axioms SectorGap.NativeWitness.down
