import EnergyPair.Surface

/-!
The physical observation is a sum of ordered pairs at the same
two sites. Apply its signs and radial powers to the compact operators
before the scalar inequality. No estimates for individual orders.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
    {A B : ℕ → CoreField J.resolution.smooth} {P Q : ℝ → H →L[ℂ] H}

theorem Sampled.scale (w : Sampled A P) (z : ℂ) :
    Sampled (fun n => (A n).scaled z) (z • P) := by
  obtain ⟨⟨m,K,g⟩,lim⟩ := w
  refine ⟨⟨m,‖z‖ * K,fun n => ?_⟩,fun c => ?_⟩
  · rw [CoreField.corner_scale]
    exact (g n).scale z
  · simp only [CoreField.corner_scale,Pi.smul_apply]
    exact (lim c).const_smul z

theorem Sampled.minus (w : Sampled A P) (t : Sampled B Q) :
    Sampled (fun n => (A n).plus ((B n).scaled (-1))) (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using w.plus (t.scale (-1))

/-- Signed log radius l means actual distance exp(l) at unit separation.
The inward parameter t used in the estimates has l=-t. -/
abbrev Probes (J : JointSpectrum H) :=
  ℝ → ∀ σ : ℝ, 0 < σ → ℕ → CoreField J.resolution.smooth

def Reads (x : Spatial) (U : Probes J) (M : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∀ (l σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
    6*(σ+φ.rOut) < ‖Real.exp l • (-x) - Real.exp l • x‖ →
      Sampled (U l σ h) (fun c => M c l)

def orderedRead (C : MultipletChart Z F) (x : Spatial) (u v : V) : Probes J :=
  fun l _ h => together C u v (Real.exp l • x) (Real.exp l • (-x)) h

def oddRead (C : MultipletChart Z F) (x : Spatial) (s v : V) : Probes J :=
  fun l σ h n => (orderedRead C x v s l σ h n).plus ((orderedRead C x s v l σ h n).scaled (-1))

def currentRead (C : MultipletChart Z F) (x : Spatial) (s a : V) : Probes J :=
  fun l σ h n => (orderedRead C x a s l σ h n).plus (orderedRead C x s a l σ h n)

def gradientRead (C : MultipletChart Z F) (x : Spatial) (s v : V) : Probes J :=
  fun l σ h n => (oddRead C x s v l σ h n).scaled (Real.exp l)

def curlRead (C : MultipletChart Z F) (x : Spatial) (s a v b : V) : Probes J :=
  fun l σ h n => ((oddRead C x s b l σ h n).plus
    (currentRead C x a v l σ h n)).scaled (Real.exp l)

theorem read_current (x : Spatial) (s a : V) :
    Reads x (currentRead C x s a) (C.logCurrent x s a) := by
  intro l σ h φ hs
  exact (sample_together C a s (Real.exp l) h hs).plus (sample_together C s a (Real.exp l) h hs)

theorem read_gradient (x : Spatial) (s v : V) :
    Reads x (gradientRead C x s v) (C.logN x s v) := by
  intro l σ h φ hs
  exact ((sample_together C v s (Real.exp l) h hs).minus
    (sample_together C s v (Real.exp l) h hs)).scale (Real.exp l)

theorem read_curl (x : Spatial) (s a v b : V) :
    Reads x (curlRead C x s a v b) (C.logM x s a v b) := by
  intro l σ h φ hs
  exact (((sample_together C b s (Real.exp l) h hs).minus
    (sample_together C s b (Real.exp l) h hs)).plus
    (read_current C x a v l σ h φ hs)).scale (Real.exp l)

#print axioms XuGap.EnergyPair.Sampled.scale
#print axioms XuGap.EnergyPair.Sampled.minus
#print axioms XuGap.EnergyPair.Probes
#print axioms XuGap.EnergyPair.Reads
#print axioms XuGap.EnergyPair.orderedRead
#print axioms XuGap.EnergyPair.oddRead
#print axioms XuGap.EnergyPair.currentRead
#print axioms XuGap.EnergyPair.gradientRead
#print axioms XuGap.EnergyPair.curlRead
#print axioms XuGap.EnergyPair.read_current
#print axioms XuGap.EnergyPair.read_gradient
#print axioms XuGap.EnergyPair.read_curl

end XuGap.EnergyPair
