import EnergyPair.FiniteWords
import EnergyPair.SignedBounds

/-!
Raw scalar data for the ordered, parity-tagged compact products.
A measurement model contains no Hilbert space or spectral projections.
The identification condition can be restricted to a single ordered
pair of labels on a single ray.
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
variable {I : Type*} {L : Filter I}


abbrev Family (I : Type*) (ι : Type) :=
  ℝ → ∀ σ : ℝ, 0 < σ → ℕ → I → Mat ι

structure Tables (I : Type*) (V ι : Type) where
  origin : ℕ → I → Mat ι
  pair : Spatial → V → V → Bool → Bool → Family I ι

def Captures (Z : ContinuumSector J Λ ι) (L : Filter I) (x : Spatial)
    (N : Family I ι) (D : Probes J) : Prop :=
  ∀ (l σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
    6*(σ+φ.rOut) < ‖Real.exp l • (-x) - Real.exp l • x‖ → ∀ n u v,
      Tendsto (fun r => N l σ h n r u v) L (𝓝 (capture Z (D l σ h) n u v))

variable {x : Spatial} {D E : Probes J} {N Q : Family I ι}

theorem Captures.plus (h : Captures Z L x N D) (g : Captures Z L x Q E) :
    Captures Z L x (fun l σ p n r i j => N l σ p n r i j + Q l σ p n r i j)
      (fun l σ p n => (D l σ p n).plus (E l σ p n)) := by
  intro l σ p φ hs n i j
  simpa only [capture,CoreField.plus,LinearMap.add_apply,Submodule.coe_add,inner_add_right] using
    (h l σ p φ hs n i j).add (g l σ p φ hs n i j)

theorem Captures.scale (h : Captures Z L x N D) (z : ℝ → ℂ) :
    Captures Z L x (fun l σ p n r i j => z l * N l σ p n r i j)
      (fun l σ p n => (D l σ p n).scaled (z l)) := by
  intro l σ p φ hs n i j
  simpa only [capture,CoreField.scaled,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    inner_smul_right] using (h l σ p φ hs n i j).const_mul (z l)

theorem Captures.minus (h : Captures Z L x N D) (g : Captures Z L x Q E) :
    Captures Z L x (fun l σ p n r i j => N l σ p n r i j - Q l σ p n r i j)
      (fun l σ p n => (D l σ p n).plus ((E l σ p n).scaled (-1))) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.plus (g.scale (fun _ => -1))

variable (T : Tables I V ι)

def ReadsGram (Z : ContinuumSector J Λ ι) (L : Filter I) (T : Tables I V ι) : Prop :=
  ∀ n u v, Tendsto (fun r => T.origin n r u v) L (𝓝 (gram Z u v))

def ReadsPair (C : MultipletChart Z F) (L : Filter I) (T : Tables I V ι)
    (x : Spatial) (u v : V) : Prop :=
  ∀ p q : Bool, Captures Z L x (T.pair x u v p q)
    (fun l _ h => tagged C u v (Real.exp l • x) (Real.exp l • (-x)) p q h)

def Tables.combined (T : Tables I V ι) (x : Spatial) (u v : V) : Family I ι :=
  fun l σ h n r i j =>
    let f := fun p q => T.pair x u v p q l σ h n r i j
    (f false false + f false true) + (f true false + f true true)

variable {T C} {u v : V}

theorem ReadsPair.combined (w : ReadsPair C L T x u v) :
    Captures Z L x (T.combined x u v) (orderedRead C x u v) :=
  ((w false false).plus (w false true)).plus ((w true false).plus (w true true))

def Both (C : MultipletChart Z F) (L : Filter I) (T : Tables I V ι)
    (x : Spatial) (s v : V) : Prop :=
  ReadsPair C L T x v s ∧ ReadsPair C L T x s v

def Tables.odd (T : Tables I V ι) (x : Spatial) (s v : V) : Family I ι :=
  fun l σ h n r i j => T.combined x v s l σ h n r i j - T.combined x s v l σ h n r i j

def Tables.current (T : Tables I V ι) (x : Spatial) (s a : V) : Family I ι :=
  fun l σ h n r i j => T.combined x a s l σ h n r i j + T.combined x s a l σ h n r i j

def Tables.gradient (T : Tables I V ι) (x : Spatial) (s v : V) : Family I ι :=
  fun l σ h n r i j => (Real.exp l : ℂ) * T.odd x s v l σ h n r i j

def Tables.curl (T : Tables I V ι) (x : Spatial) (s a v b : V) : Family I ι :=
  fun l σ h n r i j => (Real.exp l : ℂ) *
    (T.odd x s b l σ h n r i j + T.current x a v l σ h n r i j)

variable {s a b : V}

theorem Both.odd (w : Both C L T x s v) :
    Captures Z L x (T.odd x s v) (oddRead C x s v) :=
  w.1.combined.minus w.2.combined

theorem Both.current (w : Both C L T x s a) :
    Captures Z L x (T.current x s a) (currentRead C x s a) :=
  w.1.combined.plus w.2.combined

theorem Both.gradient (w : Both C L T x s v) :
    Captures Z L x (T.gradient x s v) (gradientRead C x s v) :=
  w.odd.scale (fun l => Real.exp l)

theorem Both.curl (w : Both C L T x s b) (z : Both C L T x a v) :
    Captures Z L x (T.curl x s a v b) (curlRead C x s a v b) :=
  (w.odd.plus z.current).scale (fun l => Real.exp l)

#print axioms XuGap.EnergyPair.Family
#print axioms XuGap.EnergyPair.Tables
#print axioms XuGap.EnergyPair.Captures
#print axioms XuGap.EnergyPair.Captures.plus
#print axioms XuGap.EnergyPair.Captures.scale
#print axioms XuGap.EnergyPair.Captures.minus
#print axioms XuGap.EnergyPair.ReadsGram
#print axioms XuGap.EnergyPair.ReadsPair
#print axioms XuGap.EnergyPair.Tables.combined
#print axioms XuGap.EnergyPair.ReadsPair.combined
#print axioms XuGap.EnergyPair.Both
#print axioms XuGap.EnergyPair.Tables.odd
#print axioms XuGap.EnergyPair.Tables.current
#print axioms XuGap.EnergyPair.Tables.gradient
#print axioms XuGap.EnergyPair.Tables.curl
#print axioms XuGap.EnergyPair.Both.odd
#print axioms XuGap.EnergyPair.Both.current
#print axioms XuGap.EnergyPair.Both.gradient
#print axioms XuGap.EnergyPair.Both.curl

end XuGap.EnergyPair
