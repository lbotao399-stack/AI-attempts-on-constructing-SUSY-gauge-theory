import SectorGap.TaggedWard
import SectorGap.TaggedCircle
import D4Bridge.RawOddShell

/-!
# The original RN application, with no further sector or profile inputs

Both field names, the Hilbert space and the vacuum have been fixed.
The data below contain no gap, support bound or projection identity.
They are constructed from the compact chart in TaggedSource.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace SectorGap.Tagged

variable {H V Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [Group Λ] [TopologicalSpace Λ]
    [MeasurableSpace Λ] {S : JointSpectrum H}

structure Bundle (Z : ContinuumSector S Λ (Bool × V)) (i j : Bool × V) (v : ℂ) where
  τ : Type
  F : PointMultiplet Z.fields.susy V τ
  C : MultipletChart Z F
  L : Labels C
  M : V →ₛₗ[starRingEnd ℂ] V
  conjugate : ∀ p w, Z.fields.conjugate (p,w) = (p,M w)
  ward : ActualOriginalStressWard (Z:=Z) (fun k => (false,upperStress (fzStress F 2) k 0))
  B : SpinKinematics Z.action
  Y : PointLorentz C B
  parity : PointParity Y
  cap : CapLift Z.action
  circle : PhysicalCircles L.faithful v
  right : ∀ u, OriginalE4OddShellBound851 L.faithful (L.points.rightHook.currentCurl u)
  left : ∀ u, OriginalE4OddShellBound851 L.faithful (L.points.leftHook.currentCurl u)
  chiral : ∀ f : OriginalRealCompactTest, (Z.fields.smear i f.val).act = (L.anchors.fz f).scalar
  plus : ∀ f : OriginalRealCompactTest, (Z.fields.smear j f.val).act = (L.anchors.fz f).scalarStar

variable {G : ActualRNU18Registry S V Λ} {i j : Bool × V}

theorem on_registry {Z : ContinuumSector S Λ (Bool × V)} (g : Z = G.sector)
    (u : Bundle Z i j ((Z.fields.form i).read 0 Z.fields.vacuum Z.fields.vacuum)) :
    Nonempty (Bundle G.sector i j (G.scalar i)) := by
  subst Z
  exact ⟨u⟩

theorem terminal_of_return (G : ActualRNU18Registry S V Λ)
    {d : ℝ} (hd : 0 < d) (hp : S.HP d = 0)
    (r : LinearMap.range (S.cut d).toLinearMap = Submodule.span ℂ ({(G.Ω:H)} : Set H))
    (s : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2) :
    Terminal G.sector d := by
  refine ⟨hd,G.sector.ground_energy,G.sector.vacuum_susy,hp,?_,r,?_⟩
  · intro v
    rw [S.cut_kernel hd.le v (by rw [hp]; rfl),
      S.vacuum_projection _ G.sector.fields.normalized G.sector.ground G.sector.unique]
  exact fun p k => (s p k).imp_right fun m => ⟨(norm_nonneg _).trans (S.support_future p k),m⟩

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]

set_option maxHeartbeats 2500000 in
/-- Apply the exact earlier client, including the full stress, both
original odd-shell hypotheses and the original singleton chiral slot. -/
theorem call (G : ActualRNU18Registry S V Λ) (u : Bundle G.sector i j (G.scalar i))
    (nz : G.scalar i ≠ 0) : ∃ d, Terminal G.sector d := by
  let L := u.L
  obtain ⟨_,d,hd,hp,r,s⟩ := actualRNU18Terminal G L.operators L.anchors (R u.C) L.read
    L.grade L.part L.add L.project L.detect (unturn u.F.Q) (unturn u.F.bar)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) u.F.J (fun _ _ => rfl) L.current
    (fzStress u.F 2) u.M u.conjugate (original_blocks u.F) u.ward i (L.grading u.parity)
    u.cap u.circle u.right u.left nz u.chiral
  exact ⟨d,terminal_of_return G hd hp r s⟩

end SectorGap.Tagged

#print axioms SectorGap.Tagged.on_registry
#print axioms SectorGap.Tagged.terminal_of_return
#print axioms SectorGap.Tagged.call
