import NativePair
import Determinant

/-!
# The single reduced determinant on the true graph

Keep the terminal occupied basis in ran H. Transport by 1+C₀ before
projecting to plus. Its norm cannot decrease at the transport step.
The absolute value occurs once, for a matrix in equally normalized
input and output frames. The orientation of the original coefficient
is a separate part of the two-source identity.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {A : ℝ}
variable (B : Band U A)

omit [NeZero n] in
theorem graph_gain (H C₀ : Op n) (hh : H*H=H) (hH : Hᴴ=H) (hc : H*C₀=0)
    (v : Fields n) (hv : v ∈ occupied H) :
    ‖v‖ ≤ ‖onFields (H+C₀) v‖ := by
  have eq : onFields H v = v := by
    obtain ⟨x,rfl⟩ := hv
    rw [onFields_mul,hh]
  have e : ((occupied H).orthogonalProjection (onFields (H+C₀) v) : Fields n) = v := by
    rw [show (occupied H) = LinearMap.range (onFields H) by rfl,
        onFields_projection _ hH hh,onFields_mul,mul_add,hh,hc,add_zero,eq]
  exact (congrArg norm e.symm).le.trans (projection_contraction (occupied H) (onFields (H+C₀) v))

/-- Equality in the actual chosen ordered frames. Their common norm
may equivalently be specified by two orthonormality proofs. -/
structure Reading (B : Band U A) (m : ℕ) where
  D : Matrix (Fin m) (Fin m) ℂ
  L : (Fin m → ℂ) →ₗ[ℂ] Fields n
  R : (Fin m → ℂ) →ₗ[ℂ] Fields n
  inj : Function.Injective L
  same : ∀ v, ‖R v‖ = ‖L v‖
  source : LinearMap.range L = occupied B.H
  read : ∀ v, R (D *ᵥ v) =
    ((physicalPlus n).orthogonalProjection (onFields (B.H+B.C₀) (L v)) : Fields n)

theorem reading_size {m : ℕ} (T : Reading B m) : finrank ℂ (occupied B.F) = m := by
  let L := (onFields (B.H+B.C₀)).comp T.L
  have h (v : Fin m → ℂ) : onFields B.H (L v) = T.L v := by
    have hv : T.L v ∈ occupied B.H := T.source ▸ LinearMap.mem_range_self _ v
    rw [show L v = onFields (B.H+B.C₀) (T.L v) from rfl,onFields_mul,
      mul_add,B.hh,B.hc,add_zero]
    obtain ⟨x,hx⟩ := hv
    rw [←hx,onFields_mul,B.hh]
  have inj : Function.Injective L := by
    intro u v he
    apply T.inj
    rw [←h,←h,he]
  have eq : occupied B.F = LinearMap.range L := by
    rw [(band_graph B).2.1]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have a : onFields B.H x ∈ LinearMap.range T.L := by
        rw [T.source]
        exact LinearMap.mem_range_self _ _
      obtain ⟨y,hy⟩ := a
      refine ⟨y,?_⟩
      rw [show L y = onFields (B.H+B.C₀) (T.L y) from rfl,hy,
        onFields_mul,add_mul,B.hh,B.ch]
    · rintro _ ⟨x,rfl⟩
      exact ⟨T.L x,rfl⟩
  have t := L.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj,finrank_bot,add_zero] at t
  rw [eq,t]
  simp

theorem band_volume (s : Selection) (g : ready s A n K)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    {c : ℝ} (hc : 0 < c) (small : 192*c ≤ s.ε)
    {m : ℕ} (T : Reading B m) :
    finrank ℂ (occupied B.F) + 4 = 6*n^4 ∧ finrank ℂ (missing B.F) = 4 ∧
    measuredPair (missing B.F) physicalJ K ∧ (c/(n:ℝ)) ^ (6*n^4-4) ≤ ‖T.D.det‖ := by
  obtain ⟨ran,rank,mis,_,_,_,pair,low⟩ := native_pair s g B q
  have size : 6*n^4-4 = m := by have := reading_size B T; omega
  refine ⟨rank,mis,pair,?_⟩
  rw [size]
  refine determinant_floor T.D T.L T.R T.inj T.same (by positivity) ?_
  intro v
  have hv : T.L v ∈ occupied B.H := by rw [← T.source]; exact LinearMap.mem_range_self _ v
  have hv' : onFields (B.H+B.C₀) (T.L v) ∈ occupied B.F := by
    rw [ran]
    exact LinearMap.mem_range_self _ _
  have hp : c / (n:ℝ) ≤ s.ε / (192*n) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [T.read]
  exact (mul_le_mul hp (graph_gain _ _ B.hh B.hH B.hc _ hv) (norm_nonneg _)
    (by have := s.shift.1; positivity)).trans (low ⟨_,hv'⟩)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.graph_gain
#print axioms XuGap.MagneticGrid.reading_size
#print axioms XuGap.MagneticGrid.band_volume
