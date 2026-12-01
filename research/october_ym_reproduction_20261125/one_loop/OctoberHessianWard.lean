import OctoberCurvatureWidth
import OctoberHessianLimit
import OctoberSU2Slope

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary
open scoped Topology BigOperators

/-- The reconstructed two-link picture of the physical regulated determinant
obeys both lattice gradient identities at every real external momentum. Its
other inherited symmetries include slot exchange, global color and unsigned
axis permutations. The same measured row supplies the half-width strip. -/
theorem physical_response_symmetries {G : Gauge} {σ K μ τ A Λ ε C : ℝ}
    {F : Award G} {m : ℕ → Side} (simple : G.Simple) (positive : 0 < μ)
    (hm : Tendsto (fun t => (m t).val) atTop atTop)
    (hs : 0 < σ) (hK : 0 ≤ K) (joint : ∀ i j, Firm σ K (starTrack (F i j)))
    (B : Bed) (p : Clip) (R : PathData G) (bounds : R.Bounds p τ A Λ)
    (attached : Attached B R) (floor : ∀ t, Floor B p (m t) ε C)
    (sworn : ∀ t, Bid.Sworn B (m t) G)
    (records : ∀ t, Awards F (PoleTest p R μ (n:=m t))) :
    TributeColor (profitable F) (σ/2) K Unsigned := by
  obtain ⟨regular,recorded⟩ := profit F hs hK joint
  have smooth t := pole_peaks p R μ simple bounds positive
    (rank_positive (n:=m t) μ bounds (floor t) attached (sworn t) positive).isUnit
  apply tributing hm regular (mesh_tend m hm (by linarith : 0 < σ/4))
    (fun t => recorded (m t) _ (records t)) (fun t => (smooth t).1.analyticAt)
    (fun _ => pole_green p R μ bounds positive) (fun _ => pole_colored p R μ bounds positive)
  · intro t d lt pos
    rw [show d = 1 by omega]
    ext1 x
    rw [iteratedFDeriv_one_apply, (smooth t).2]
    rfl
  · intro t s admissible
    exact pole_flip p R μ bounds positive s admissible

#print axioms physical_response_symmetries

/-- Two-link Ward, exchange and permutation identities remove the constant
and linear jets. The source division theorem then factors the full response
through the plaquette curl in each leg on the whole real momentum torus. -/
theorem curvature_of_response_at_width (G : Gauge) (σ : ℝ) (hs : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : ℝ) (f : Picture G 1),
      0 ≤ K → TributeColor f σ K Unsigned →
      (∀ i j, Rays 2 (f i j ∘ axes)) ∧ ∃ V : Skin G 1, Shades V f (σ/32768) (K*M) := by
  obtain ⟨M,hM,lift⟩ := veins_width G σ hs
  refine ⟨M,hM,?_⟩
  intro K f hK symm
  have low (i j) : Rays 2 (f i j ∘ axes) := by
    obtain ⟨a,ha⟩ := axisEquiv.surjective (j 0)
    obtain ⟨b,hb⟩ := axisEquiv.surjective (j 1)
    rw [show j = ![coord a,coord b] from funext (fun v => by
      fin_cases v
      · exact ha.symm
      · exact hb.symm)]
    exact roads_extent (symm.crop_edict (fun _ h => h) i a b)
  obtain ⟨V,hV,_⟩ := lift K 0 f hK symm.toFeatures low
  exact ⟨low,V,hV⟩

#print axioms curvature_of_response_at_width

theorem curvature_of_response (G : Gauge) (σ : ℝ) (hs : 0 < σ) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ σ ∧ 0 ≤ M ∧ ∀ (K : ℝ) (f : Picture G 1),
      0 ≤ K → TributeColor f σ K Unsigned →
      (∀ i j, Rays 2 (f i j ∘ axes)) ∧ ∃ V : Skin G 1, Shades V f η (K*M) := by
  obtain ⟨M,hM,lift⟩ := curvature_of_response_at_width G σ hs
  exact ⟨σ/32768,M,by positivity,by linarith,hM,lift⟩

/-- The very symbol recording every admitted physical determinant Hessian
has a real, exponentially summable curvature representation at each block. -/
theorem physical_curvature_supplier (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : Side) (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ),
      R.Bounds p τ A Λ → Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → ∀ (s : ℕ → Side),
      Tendsto (fun t => (s t).val) atTop atTop → (∀ t, Bid.Sworn B (s t) G) →
      ∃ (F : Award G) (z K η M : ℝ) (V : Skin G 1),
        0 < z ∧ 0 ≤ K ∧ 0 < η ∧ η ≤ z/2 ∧ 0 ≤ M ∧
        (∀ i j, Firm z K (starTrack (F i j))) ∧
        (∀ n, Bid.Sworn B n G → Awards F (PoleTest p R (inch L) (n:=n))) ∧
        (∀ b, |alphaPay b (profitable F) + G.slopeConstant * Real.log L.val| ≤ D) ∧
        TributeColor (profitable F) (z/2) K Unsigned ∧
        (∀ i j, Rays 2 (profitable F i j ∘ axes)) ∧ Shades V (profitable F) η (K*M) := by
  obtain ⟨D,hD,rows⟩ := cofinal_hessian_limit G simple σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨D,hD,?_⟩
  intro L B p R Λ bounds attached metric clip floor s grows sworn
  obtain ⟨F,z,K,hz,hK,joint,records,logBound,_⟩ :=
    rows L B p R Λ bounds attached metric clip floor s grows sworn
  have symm := physical_response_symmetries simple (inch_pos L) grows hz hK joint B p R
    bounds attached (fun t => floor (s t)) sworn (fun t => records _ (sworn t))
  obtain ⟨η,M,hη,le,hM,lift⟩ := curvature_of_response G (z/2) (by positivity)
  obtain ⟨low,V,hV⟩ := lift K (profitable F) hK symm
  exact ⟨F,z,K,η,M,V,hz,hK,hη,le,hM,joint,records,logBound,symm,low,hV⟩

#print axioms curvature_of_response
#print axioms physical_curvature_supplier

/-- One inhabited SU(2) Wilson starting record serves every block side and
every positive period. The curvature kernel and both Ward identities belong
to precisely the response whose measured coefficient has the October slope. -/
theorem su2_wilson_curvature_response_on_strip :
    ∃ (p : Clip) (B : Bed) (R : PathData Next.Foundations.SUtwo) (c D : ℝ),
      0 < c ∧ 0 ≤ D ∧ Next.Free.Defined 1 0 (Next.Free.Train.top 4) B ∧ Attached B R ∧
      (∀ n : Side, ∀ d : ℕ, d ≤ 4 → SameJet d
        (fun x => mainTerm p R (represent (x : fieldDir Next.Foundations.SUtwo n 1)))
        (fun x => Wilson.energy (represent x))) ∧
      ∀ L : Side, ∃ (F : Award Next.Foundations.SUtwo) (K M : ℝ)
        (V : Skin Next.Foundations.SUtwo 1), 0 ≤ K ∧ 0 ≤ M ∧
        (∀ i j, Firm (inch L*c) K (starTrack (F i j))) ∧
        (∀ n : Side, Awards F (PoleTest p R (inch L) (n:=n))) ∧
        TributeColor (profitable F) ((inch L*c)/2) K Unsigned ∧ Shades V (profitable F) (inch L*c/65536) (K*M) ∧
        (∀ b, |alphaPay b (profitable F) + 11/(3*Real.pi^2) * Real.log L.val| ≤ D) ∧
        ∀ (n : ℕ → Side), Tendsto (fun t => (n t).val) atTop atTop → ∀ b,
          Tendsto (fun t => first_hessian_quotient (PoleTest p R (inch L) (n:=n t)) b)
            atTop (𝓝 (alphaPay b (profitable F))) := by
  let G := Next.Foundations.SUtwo
  have simple : G.Simple := OctoberSU2Lie.simple
  obtain ⟨γ,σ,ε,C,hγ,hs,he,hC,bed⟩ := Next.Free.strong_bed 1 0 zero_lt_one le_rfl
    (le_refl 4)
  let p : Clip := ⟨γ/2,γ/64,1,by positivity,by positivity,by linarith,zero_lt_one⟩
  have clip : p.direct ≤ γ := by dsimp [p]; linarith
  obtain ⟨B,defined,_,covered,floor,sworn,top⟩ := bed p clip (Next.Free.Train.top 4)
  obtain ⟨τ,A,hτ,_,hA,path⟩ := launch G σ C γ hs hγ.le
  obtain ⟨R,_,attached,_,budget,jets⟩ := path walent walentes p B ε C clip
    covered.2.2.2.1 floor (fun t => sworn (walent t) G) (fun t => top rfl (walent t))
  let cap := max A (rowPrice σ C)
  have bounds := budget τ cap 0 hτ le_rfl (le_max_left ..) (le_max_right ..) le_rfl
  obtain ⟨c,D,hc,hD,rows⟩ := common_hessian_supplier_on_strip G simple σ ε C γ τ cap hs he hC.le
    hγ.le hτ (hA.trans (le_max_left ..))
  refine ⟨p,B,R,c,D,hc,hD,defined,attached,?_,?_⟩
  · intro n d hd
    have allSides : walent (n.val-1) = n := Subtype.ext (Nat.sub_add_cancel n.property)
    exact (congrArg (fun v : Side => SameJet d
      (fun x => mainTerm p R (represent (x : fieldDir G v 1)))
      (fun x => Wilson.energy (represent x))) allSides).mp (jets (n.val-1) d hd)
  intro L
  obtain ⟨F,K,hK,joint,seqRecords,logBound⟩ := rows L walent walentes B p R 0
    bounds attached covered.2.1 clip floor (fun t => sworn (walent t) G)
  have records (n : Side) : Awards F (PoleTest p R (inch L) (n:=n)) := by
    have allSides : walent (n.val-1) = n := Subtype.ext (Nat.sub_add_cancel n.property)
    exact (congrArg (fun v : Side => Awards F (PoleTest p R (inch L) (n:=v))) allSides).mp
      (seqRecords (n.val-1))
  have hz := mul_pos (inch_pos L) hc
  have symm := physical_response_symmetries simple (inch_pos L) walentes hz hK joint B p R
    bounds attached (fun t => floor (walent t)) (fun t => sworn (walent t) G) seqRecords
  obtain ⟨M,hM,lift⟩ := curvature_of_response_at_width G ((inch L*c)/2) (by positivity)
  obtain ⟨_,V,curv⟩ := lift K (profitable F) hK symm
  rw [show inch L*c/2/32768 = inch L*c/65536 by ring] at curv
  refine ⟨F,K,M,V,hK,hM,joint,records,symm,curv,?_,?_⟩
  · simpa only [G,su2_slope] using logBound
  intro n grows b
  exact two_sample_limit simple (inch_pos L) joint n grows B p R bounds attached floor
    (fun t => sworn (n t) G) (fun t => records (n t)) b

#print axioms su2_wilson_curvature_response_on_strip

theorem su2_wilson_curvature_response :
    ∃ (p : Clip) (B : Bed) (R : PathData Next.Foundations.SUtwo) (D : ℝ),
      0 ≤ D ∧ Next.Free.Defined 1 0 (Next.Free.Train.top 4) B ∧ Attached B R ∧
      (∀ n : Side, ∀ d : ℕ, d ≤ 4 → SameJet d
        (fun x => mainTerm p R (represent (x : fieldDir Next.Foundations.SUtwo n 1)))
        (fun x => Wilson.energy (represent x))) ∧
      ∀ L : Side, ∃ (F : Award Next.Foundations.SUtwo) (z K η M : ℝ)
        (V : Skin Next.Foundations.SUtwo 1), 0 < z ∧ 0 ≤ K ∧ 0 < η ∧ η ≤ z/2 ∧ 0 ≤ M ∧
        (∀ i j, Firm z K (starTrack (F i j))) ∧
        (∀ n : Side, Awards F (PoleTest p R (inch L) (n:=n))) ∧
        TributeColor (profitable F) (z/2) K Unsigned ∧ Shades V (profitable F) η (K*M) ∧
        (∀ b, |alphaPay b (profitable F) + 11/(3*Real.pi^2) * Real.log L.val| ≤ D) ∧
        ∀ (n : ℕ → Side), Tendsto (fun t => (n t).val) atTop atTop → ∀ b,
          Tendsto (fun t => first_hessian_quotient (PoleTest p R (inch L) (n:=n t)) b)
            atTop (𝓝 (alphaPay b (profitable F))) := by
  obtain ⟨p,B,R,c,D,hc,hD,bed,attached,jets,rows⟩ := su2_wilson_curvature_response_on_strip
  refine ⟨p,B,R,D,hD,bed,attached,jets,?_⟩
  intro L
  obtain ⟨F,K,M,V,hK,hM,joint,records,symm,curv,logBound,limit⟩ := rows L
  have hz := mul_pos (inch_pos L) hc
  exact ⟨F,inch L*c,K,inch L*c/65536,M,V,hz,hK,by positivity,by linarith,hM,
    joint,records,symm,curv,logBound,limit⟩

#print axioms su2_wilson_curvature_response
end YM.OctoberShell
