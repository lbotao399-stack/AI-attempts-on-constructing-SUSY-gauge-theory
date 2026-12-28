import XuGap.BandColumn

/-!
# The strict little-o estimate for a compressed real tensor, Xu D.3

The three estimates here have different quantifiers. The column norm
is fixed once. The profile depends on the desired accuracy and region.
The scale threshold for the vacuum is chosen only after that profile.
-/
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
  {a : ι} {X : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

def bandTests (F : ContinuumFields S.resolution ι) (a : ι) (e : GapScale) (η : ℝ) :=
  F.tests (localCone (η / e)) (F.parity a)

/-- The kinematic smearing assumptions do not include any common bound. -/
def SmearIdentities (F : ContinuumFields S.resolution ι) (a : ι)
    (X : ℝ → H →L[ℂ] H) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (e : GapScale),
    Nonempty (BandSmearing S F a X b u e)

theorem fifth_columns (w : FieldGrowth X 5 C m) (hc : PointCompression S X)
    (ha : F.conjugate a = a) (hg : S.cut 0 F.vacuum = F.vacuum)
    (hs : SmearIdentities F a X) (hv : StrictVacuum X F.vacuum) :
    ShortColumns lowScales (fun e => S.cut e) (fun e => fifth X e 1)
      F.vacuum (bandTests F a) := by
  have hk := fifthConstant_nonneg w.constant m
  refine ⟨windowCost (5+m) (fifthConstant C m) + 1,
    add_nonneg (windowCost_nonneg _ hk) zero_le_one,?_⟩
  intro δ η hd hd' hη _ σ hσ
  have hr : 0 < η/4 := by positivity
  obtain ⟨b,hb,he⟩ := spatial_bump hk hr hd
  obtain ⟨u,hu⟩ := short_seed hk hr hd
  let A (e : GapScale) := Classical.choice (hs _ hr b u e)
  have av (e) := (A e).average w
  have sp (e) : ((A e).right w).Spectral := (A e).spectrum
  have bd (e) := (A e).unit w
  obtain ⟨c,hc'⟩ := short_lift hk (Eventually.of_forall fun e => S.cut_band (e:GapScale))
    av sp bd (bandOrbit_vacuum A w hv hg) hr hd hd' hu
    (fun e => (bandOrbit_error A w hc e).trans he)
    (Λ := bandTests F a) (η := η) (d := S.resolution.dense)
    (Eventually.of_forall (bandOrbit_local A w ha hg hη hb))
  filter_upwards [hc' σ hσ] with e he'
  obtain ⟨B,_,_,hx,hk',hz⟩ := he'
  exact ⟨B,hx,hk',hz⟩

theorem fifth_lift (w : FieldGrowth X 5 C m) (hc : PointCompression S X)
    (ha : F.conjugate a = a) (hg : S.cut 0 F.vacuum = F.vacuum)
    (hs : SmearIdentities F a X) (hv : StrictVacuum X F.vacuum)
    (hm : UniformBall lowScales (fun e => S.cut e) F.vacuum (bandTests F a)) :
    Tendsto (fun e => fifth X e 1) lowScales (𝓝 0) :=
  uniform_separation (Eventually.of_forall fun e => S.cut_band e) hm
    (fifth_columns w hc ha hg hs hv)

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem tensor_little_o {D : κ → ℝ → H →L[ℂ] H} {i : κ → ι}
    (w : ∀ j, ∃ K n, FieldGrowth (D j) 5 K n)
    (hc : ∀ j, PointCompression S (D j))
    (ha : ∀ j, F.conjugate (i j) = i j) (hg : S.cut 0 F.vacuum = F.vacuum)
    (hs : ∀ j, SmearIdentities F (i j) (D j))
    (hv : ∀ j, StrictVacuum (D j) F.vacuum)
    (hm : ∀ j, UniformBall lowScales (fun e => S.cut e) F.vacuum (bandTests F (i j))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude D E ≤ δ * E^5 := by
  intro δ hd
  refine fifth_all (fun j => ?_) hd
  obtain ⟨K,n,hw⟩ := w j
  exact fifth_lift hw (hc j) (ha j) hg (hs j) (hv j) (hm j)

#print axioms XuGap.fifth_columns
#print axioms XuGap.fifth_lift
#print axioms XuGap.tensor_little_o

end XuGap
