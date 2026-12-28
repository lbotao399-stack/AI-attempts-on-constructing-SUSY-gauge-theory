import ChosenTerminal
import OrderedLimits

/-!
# One fixed positive Haar patch for all depths on the prescribed side
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {C a r : ℝ}

theorem undisplaced_admission (d : Admitted p S C a r)
    {A : Config S.n} (q : A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4))
    (k : ℕ) (hC : 0 ≤ C) :
    Witness p.s S.c k (3^p.j) A 0 (sampledH k (seam A)) := by
  have e : A ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4) := q
  have w : 0 ≤ connectedPrice p.s C a := rowPrice_nonneg hC (chart_positive _).le
  have z : Stationary (0 : Matrix (ActualNativePhysicalSignMatrix.FullIndex S.n)
      (ActualNativePhysicalSignMatrix.FullIndex S.n) ℂ) (connectedPrice p.s C a) := by
    refine ⟨_,(zeroStationary S.n).hc,(zeroStationary S.n).hr,w,
      (zeroStationary S.n).real,?_,?_⟩
    · intro i
      simpa using mul_nonneg w (sq_nonneg (S.n:ℝ)⁻¹)
    · intro i
      simpa using mul_nonneg w (sq_nonneg (S.n:ℝ)⁻¹)
  have y := native_witness p.p.le (p.loops _ A e) d.large.2.1 z d.large.1 e S.hc d.terminal.small k
  have u := loss_ready d.large.2.1
  have h := p.p
  have f : terminalGraph k A 0 = sampledH k (seam A) :=
    congrArg pullMatrix (graph_zero _ (native_self _ _)
      (native_idem (by positivity) (p.loops _ A e) (by linarith only [u]) k))
  rwa [f] at y

theorem patch_result :
    ∃ p : PatchChoice, ∀ C a B r : ℝ, 0 ≤ C → 0 < a → 0 < r →
      ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
        ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) → S.c ≤ p.c →
        ∃ d : Admitted p S C a r,
          0 < S.volume ∧
          S.volume ≤ (linkMeasure S.n).real (patch (center d.terminal) ((S.n:ℝ)⁻¹^4)) ∧
          0 < profiles S (3^p.j) ∧
          (∀ w : ℝ, w ≤ unitGrowth x/x →
             (S.n:ℝ)^4*w ≤ 81*Real.exp (-((Real.log (Real.log x))^2)/2)) ∧
          ∀ A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4), good d.terminal A ∧
            ∀ k, Witness p.s S.c k (3^p.j) A 0 (sampledH k (seam A)) ∧
            ∀ z : ConnectedRows S.n C a,
              Witness p.s S.c k (3^p.j) A (z.read A) (terminalGraph k A (z.read A)) := by
  obtain ⟨p⟩ := patch_choice
  refine ⟨p,?_⟩
  intro C a B r hC _ hr
  filter_upwards [admitted_eventually p C a B hr] with x h
  intro i b S sx side c
  obtain ⟨d,v⟩ := h i b S sx side c
  exact ⟨d,S.volume_pos,haar_volume _ _ d.terminal.chart,
    profiles_positive S (frequency_positive d.terminal),v,fun A q =>
      ⟨terminal_admission d.terminal q,fun k =>
        ⟨undisplaced_admission d q k hC,fun z => (admitted_witness d q k z).2⟩⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.undisplaced_admission
#print axioms XuGap.MagneticGrid.patch_result
