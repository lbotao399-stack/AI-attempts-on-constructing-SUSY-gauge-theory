import ShcSub

/-!
# Exact recovery of the native shell law and its converse
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

variable {T : Theory} {F : Frame freeM T} {N : ℕ} {σ : ℕ → ℕ}

theorem shell_of_entries (h : ShellEntries F) : F.Shell := by
  intro m a b n hm g hg S hs hp hd hu σ k V E₀ V₀ t closed e v
  have f := along_of_tests (h m a b n hm g hg S ⟨hs,hp,hd,hu⟩)
  obtain ⟨x,hx,tx⟩ := pack (K := sourceLine T S) e
    (fun i => Submodule.mem_span_singleton.mpr ⟨k i,rfl⟩)
  obtain ⟨y,hy,ty⟩ := pack (K := LinearMap.ker (T.δb 0)) v (fun i => LinearMap.mem_ker.mpr (closed i))
  obtain ⟨z,hz,tz⟩ := f σ x y E₀ V₀ t hx hy tx ty
  obtain ⟨w,hw,tw⟩ := unpack hz tz
  choose B aB eB using hw
  exact ⟨B,aB,tw.congr fun i => (eB i).symm⟩

theorem entries_of_shell (h : F.Shell) : ShellEntries F := by
  intro m a b n hm g hg S hs
  obtain ⟨s,p,d,u⟩ := hs
  apply tests_of_along
  intro σ x y v w t hx hy a' b'
  obtain ⟨X,hX,tX⟩ := unpack hx a'
  obtain ⟨Y,hY,tY⟩ := unpack hy b'
  choose k e using fun i => Submodule.mem_span_singleton.mp (hX i)
  obtain ⟨B,hB,tB⟩ := h m a b n hm g hg S s p d u σ k Y v w t
    (fun i => LinearMap.mem_ker.mp (hY i)) (tX.congr fun i => (e i).symm) tY
  exact pack tB (fun i => ⟨B i,hB i,rfl⟩)

theorem shell_iff (F : Frame freeM T) : ShellEntries F ↔ F.Shell :=
  ⟨shell_of_entries,entries_of_shell⟩

#print axioms FrameRotation.shell_of_entries
#print axioms FrameRotation.entries_of_shell
#print axioms FrameRotation.shell_iff
end FrameRotation
