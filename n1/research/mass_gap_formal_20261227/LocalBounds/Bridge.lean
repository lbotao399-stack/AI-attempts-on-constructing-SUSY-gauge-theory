import LocalBounds.Projection
import LocalBounds.Null

/-!
Finite reconstruction of the projected tensor from its two chiral variations.
The common realization supplies the momentum/current blocks and the odd
identification below. The projected even reconstruction is a conclusion.
The reverse input is filtered with the conjugate kernel BEFORE taking stars.
-/

noncomputable section
open Filter Topology MeasureTheory Asymptotics
open scoped ComplexConjugate
namespace XuGap.D12

abbrev Slot := Bool × D1.S × Fin 4

def spinor (n : Fin 4) : D1.Z :=
  if n = 0 then D1.north else if n = 1 then D1.south
  else if n = 2 then D1.plus else D1.minus

private theorem real_spinor (n : Fin 4) :
    (conj (spinor n).1, conj (spinor n).2) = spinor n := by
  unfold spinor
  split_ifs <;> simp [D1.north, D1.south, D1.plus, D1.minus]

section Synthesis
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def sample (X : D1.Three V) (a : Slot) : V :=
  D1.R (if a.1 then X else D1.swap X) (spinor a.2.2) a.2.1

def cubic (y : Slot → V) (d : Bool) (b : D1.S) : D1.Cubic V :=
  D1.recover (y (d,b,0)) (y (d,b,1)) (y (d,b,2)) (y (d,b,3))

def assemble (y : Slot → V) : D1.Three V := fun u v w =>
  (1/2 : ℂ) • (D1.eps u.1 v.1 • cubic y true w.1 u.2 v.2 w.2 +
               D1.eps u.2 v.2 • cubic y false w.2 u.1 v.1 w.1)

def synth (y : Slot → V) (i : D1.Index) :=
  D1.cart3 (assemble y) i.1 i.2.1 i.2.2

private theorem samples (X : D1.Three V) : assemble (sample X) = D1.project X := by
  funext u v w
  obtain ⟨a,i⟩ := u
  obtain ⟨c,j⟩ := v
  obtain ⟨b,k⟩ := w
  rw [D1.resolution, D1.polarize, D1.polarize]; rfl

private theorem mapCart (L : V →ₗ[ℂ] W) (v : D1.Vec → V) (i : Fin 4) :
    L (D1.cart v i) = D1.cart (fun u => L (v u)) i := by
  unfold D1.cart
  split_ifs <;> simp only [map_smul, map_add, map_sub]

private theorem mapCubic (L : V →ₗ[ℂ] W) (y : Slot → V) (d : Bool)
    (b i j k : D1.S) :
    L (cubic y d b i j k) = cubic (fun a => L (y a)) d b i j k := by
  unfold cubic D1.recover
  split <;> simp only [map_smul, map_add, map_sub]

private theorem mapSynth (L : V →ₗ[ℂ] W) (y : Slot → V) (i : D1.Index) :
    L (synth y i) = synth (fun a => L (y a)) i := by
  simp only [synth, D1.cart3, mapCart, assemble, map_smul, map_add, mapCubic]

def combine (Y : Slot → W) : (Slot → ℂ) →ₗ[ℂ] W where
  toFun u := ∑ a, u a • Y a
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

def unitVector (a : Slot) : Slot → ℂ := fun j => if j = a then 1 else 0

private theorem atUnit (Y : Slot → W) (a : Slot) : combine Y (unitVector a) = Y a := by
  change (∑ j, (if j = a then (1 : ℂ) else 0) • Y j) = Y a
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def gain (k : ℝ) (d : Bool) : ℂ :=
  if d then (Complex.I * k)⁻¹ else star ((Complex.I * k)⁻¹ : ℂ)

def weights (k : ℝ) (i : D1.Index) : Slot → ℂ :=
  synth (fun a => gain k a.1 • unitVector a) i

theorem expansion (k : ℝ) (X : D1.Three V) (L : V →ₗ[ℂ] W) (Y : Slot → W)
    (h : ∀ a, L (sample X a) = gain k a.1 • Y a) (i : D1.Index) :
    L (D1.cart3 (D1.project X) i.1 i.2.1 i.2.2) = ∑ a, weights k i a • Y a := by
  rw [← samples X]
  change L (synth (sample X) i) = combine Y (weights k i)
  unfold weights
  simp only [mapSynth, h, map_smul, atUnit]

end Synthesis

/-- Pauli rows for the two directions. The order is (1z,0z). -/
def row (z : D1.Z) (a : D1.S) : D2.Dir :=
  let f := fun i : Fin 4 => D1.mix z (fun j =>
    D1.spin (fun l => if l = i then (1 : ℂ) else 0) (a,j))
  (fun i => (f i).re, fun i => (f i).im)

def direct (b : D1.S) (n : Fin 4) : D2.Channel where
  direct := true
  outer := b
  inner := fun j => if j = 0 then (spinor n).1 else (spinor n).2
  v := row (spinor n) 1
  w := row (spinor n) 0

def channel (a : Slot) : D2.Channel :=
  let t := direct a.2.1 a.2.2
  if a.1 then t else t.conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {S : Superalgebra D} {cut : ℝ → D2.Op H}
  {r : EnergyCut (S.P 0) cut} {V τ : Type*} [AddCommGroup V] [Module ℂ V]
  {P : PointMultiplet S V τ} {T : D1.Vec → D1.Vec → V} {k E : ℝ} {he : 0 ≤ E}

abbrev Blocks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Bool → ℕ → ℝ → D2.Block H

def blocks (u : Blocks H) (a : Slot) (m : ℕ) (e : ℝ) : D2.Block H :=
  if a.1 then u true m e else (u false m e).reverse

def testCut (d : Bool) : LowPass := if d then unitCut else D1.reverseCut unitCut

def bandFilter (U : Translations H) (d : Bool) (e : ℝ) (m : ℕ) :=
  D1.annulus U (testCut d) (shellRadius e m) (shellRadius e (m+1))

/-- Before the last charge. Use unnormalized curl and physical momenta.
All eight polarizations at a fixed filter share a single current block. -/
def OddLink (B : D1.Band P r he T) (u : Blocks H) : Prop :=
  ∀ d m b n, bandFilter B.trans d E m (B.read (D1.curl P (spinor n))) =
    (Complex.I * descentPhase) • (direct b n).odd S r E (u d m E)

omit [CompleteSpace H] in
/-- The unfiltered identity holds for every complex spinor. -/
theorem factor (P : PointMultiplet S V τ) (z : D1.Z) :
    D1.curl P z = D1.barz P z (D1.currentCurl P z) := by
  have commute (a i j : D1.S) (v : V) :
      P.deriv a i (P.bar j v) = P.bar j (P.deriv a i v) := by
    apply P.detects
    intro f t
    simp only [P.hd, P.hbar, S.dotted_deriv]
  have move (a : D1.S) (v : V) :
      D1.pz P z a (D1.barz P z v) = D1.barz P z (D1.pz P z a v) := by
    simp only [D1.pz, D1.barz, D1.mix, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, commute]
    module
  rw [D1.curl, D1.currentCurl, move, move, map_sub]

def filtered (B : D1.Band P r he T) (d : Bool) (m : ℕ) :=
  (bandFilter B.trans d E m).comp B.read

/-- Single-field identities in a physical realization. No tensor or
last variation occurs here. M acts on the same band as the filtered J. -/
structure Laws (B : D1.Band P r he T) (u : Blocks H) : Prop where
  current : ∀ d m n a, filtered B d m (D1.jz P (spinor n) a) =
    (u d m E).U (row (spinor n) a)
  momentum : ∀ d m n a b,
    filtered B d m (D1.pz P (spinor n) a (D1.jz P (spinor n) b)) =
      Complex.I • gradedAction ((u d m E).M (row (spinor n) a)) false
        (filtered B d m (D1.jz P (spinor n) b))
  dotted : ∀ d m j v, (∀ f, P.smear f true v = 0) →
    filtered B d m (P.bar j v) = descentPhase •
      gradedAction (D2.charge S r true j E) false (filtered B d m v)

theorem oddLink_of_laws (B : D1.Band P r he T) (u : Blocks H)
    (laws : Laws B u) : OddLink B u := by
  intro d m b n
  have even : ∀ f, P.smear f true (D1.currentCurl P (spinor n)) = 0 := by
    intro f
    simp only [D1.currentCurl, D1.pz, D1.jz, D1.mix, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_add, map_smul, P.hd, P.hJ, if_true,
      map_zero, smul_zero, add_zero, sub_zero]
  have h : filtered B d m (D1.currentCurl P (spinor n)) =
      Complex.I • (u d m E).curl (row (spinor n) 1) (row (spinor n) 0) := by
    rw [D1.currentCurl, map_sub, laws.momentum, laws.momentum, laws.current,
        laws.current, ← smul_sub]; rfl
  change filtered B d m (D1.curl P (spinor n)) = _
  rw [factor]
  have hd (j : D1.S) := laws.dotted d m j _ even
  simp only [D1.barz, D1.mix, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, hd, h, gradedAction_even,
    D2.Channel.odd, direct, Fin.sum_univ_two, if_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false, mul_smul_comm, smul_mul_assoc,
    ← smul_sub]
  module

private theorem oneSample (B : D1.Band P r he T) (o : Bool) (hk : k ≠ 0)
    (stress : D1.Stress P T k) (u : Blocks H) (link : OddLink B u)
    (d : Bool) (m : ℕ) (b : D1.S) (n : Fin 4) :
    bandFilter B.trans d E m (B.read (D1.R (D1.raw P o k T) (spinor n) b)) =
      (Complex.I * k)⁻¹ • (direct b n).last S r E (u d m E) := by
  have hn : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  have v := D1.projected_variation P o hk stress (spinor n) b
  rw [D1.projected_R] at v
  have q := congrArg (fun x => bandFilter B.trans d E m (B.read x)) v.symm
  simp only [map_smul, map_neg, B.charge b _ (D1.curl_odd P (spinor n))] at q
  have move := D1.move_charge B.trans (testCut d) (shellRadius E m)
    (shellRadius E (m+1)) (S.cutQ r he b) (B.read (D1.curl P (spinor n)))
    (B.left b) (B.right b)
  unfold bandFilter at q
  have l := link d m b n
  unfold bandFilter at l
  rw [move, l, map_smul, smul_smul,
      show descentPhase * (Complex.I * descentPhase) = -1 by
        rw [mul_left_comm, descentPhase_sq, Complex.I_mul_I],
      neg_one_smul, neg_neg] at q
  have outer : D2.charge S r (!(direct b n).direct) (direct b n).outer E =
      S.cutQ r he b := by simp [D2.charge, direct, he]
  rw [D2.Channel.last, outer, ← D1.anti_apply, ← q, inv_smul_smul₀ hn]; rfl

theorem atBand (B : D1.Band P r he T) (o : Bool) (hk : k ≠ 0)
    (stress : D1.Stress P T k) (u : Blocks H) (link : OddLink B u)
    (i : D1.Index) (m : ℕ) :
    D2.annulus B.trans (D1.component B o k i) E m =
      ∑ a, weights k i a • (channel a).last S r E (blocks u a m E) := by
  refine expansion k (D1.raw P o k T) ((bandFilter B.trans true E m).comp B.read)
    (fun a => (channel a).last S r E (blocks u a m E)) ?_ i
  rintro ⟨d,b,n⟩
  cases d
  · have ad := D1.adjoint_R B.read _ (D1.adjoint_raw B o k) (spinor n) b
    rw [real_spinor] at ad
    change D1.annulus B.trans unitCut (shellRadius E m) (shellRadius E (m+1))
        (B.read (D1.R (D1.swap (D1.raw P o k T)) (spinor n) b)) =
      star ((Complex.I * k)⁻¹ : ℂ) • (direct b n).conjugate.last S r E (u false m E).reverse
    rw [← ad, D1.reversed B.trans B.dual]
    exact (congrArg star (oneSample B o hk stress u link false m b n)).trans
      (by rw [star_smul, D2.Channel.last_star])
  · exact oneSample B o hk stress u link true m b n

/-- Attach both D2 premises to the very same choice of translations.
All other hypotheses of D2.real_tensor still belong to the caller. -/
theorem inputs (P : PointMultiplet S V τ) (r : EnergyCut (S.P 0) cut)
    (T : D1.Vec → D1.Vec → V) (read : ℝ → V →ₗ[ℂ] D2.Op H)
    (U : ℝ → Translations H) (u : Blocks H) (o : Bool)
    (hk : k ≠ 0) (stress : D1.Stress P T k) {C : ℝ} (hc : 0 ≤ C)
    (shared : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ he : 0 ≤ E, ∃ F : D1.Smears P r he T,
      F.read = read E ∧ F.trans = U E ∧ D1.ShellInput (D1.from_smears F) C ∧
      Laws (D1.from_smears F) u) :
    D2.Reconstruction S r (D1.values P T read o k) U channel (weights k) (blocks u) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i,
      Nonempty (TensorBand (U E) (D1.values P T read o k i E)
        (fun j => D1.gradients P T read o k j E) E K) := by
  constructor
  · unfold D2.Reconstruction
    filter_upwards [shared] with E h
    obtain ⟨he,F,hf,ht,_,hl⟩ := h
    intro i m
    unfold D1.values
    rw [← hf, ← ht]
    exact atBand (D1.from_smears F) o hk stress u (oddLink_of_laws _ _ hl) i m
  · refine ⟨D1.loss P.cX k * C, mul_nonneg (D1.loss_nonneg _ _) hc, ?_⟩
    filter_upwards [shared] with E h
    obtain ⟨he,F,hf,ht,hs,_⟩ := h
    intro i
    unfold D1.values D1.gradients
    rw [← hf, ← ht]
    exact (D1.projection_and_shell F o hk stress hs i).2.2.2.2

#print axioms XuGap.D12.expansion
#print axioms XuGap.D12.factor
#print axioms XuGap.D12.oddLink_of_laws
#print axioms XuGap.D12.atBand
#print axioms XuGap.D12.inputs

/-- The laws on the odd channels need no shell estimate. This separation
lets us import the latter from a finite set of displacement tests. -/
theorem fz_reconstruction (P : PointMultiplet S V τ) (r : EnergyCut (S.P 0) cut)
    (χ : V) (read : ℝ → V →ₗ[ℂ] D2.Op H)
    (U : ℝ → Translations H) (u : Blocks H) (o : Bool) (hk : k ≠ 0)
    (shared : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ he : 0 ≤ E, ∃ F : D1.RealSmears P r he,
      F.trans = U E ∧ F.read = read E ∧ ∃ hχ : ∀ n,
        CoreAdjoint (D1.tested P (F.test n) χ) (D1.tested P (F.test n) χ),
        Laws (D1.from_smears (D1.generated F χ k hχ)) u) :
    D2.Reconstruction S r (D1.values P (D1.fzTensor P k χ) read o k)
      U channel (weights k) (blocks u) := by
  unfold D2.Reconstruction
  filter_upwards [shared] with E h
  obtain ⟨he,F,ht,hf,hχ,hl⟩ := h
  intro i m
  unfold D1.values
  rw [← hf, ← ht]
  exact atBand (D1.from_smears (D1.generated F χ k hχ)) o hk
    (D1.fz_stress P hk χ) u (oddLink_of_laws _ _ hl) i m

variable {X G W : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G]
  [MulAction G X] [MeasurableSMul₂ G X] [MeasurableMul G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {μ : Measure X} [SigmaFinite μ] {R : G → D2.V ≃L[ℝ] D2.V}
  {J : X → D2.V →L[ℝ] W} {freq : X → D2.V →ₗ[ℝ] ℝ}
  {Ω : D} {s : D2.Split H}

/-- The actual D1 real tensor satisfies D2 on one translation family.
The two conclusions on the origin and punctured cone refer to the very
same compression that appears in the norm and vacuum estimates. -/
theorem fz_vacuum (P : PointMultiplet S V τ) (r : EnergyCut (S.P 0) cut)
    (χ : V) (read : ℝ → V →ₗ[ℂ] D2.Op H)
    (U : ℝ → Translations H) (u : Blocks H) (o : Bool) (hk : k ≠ 0)
    (shared : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ he : 0 ≤ E, ∃ F : D1.RealSmears P r he,
      F.trans = U E ∧ F.read = read E ∧ ∃ hχ : ∀ n,
        CoreAdjoint (D1.tested P (F.test n) χ) (D1.tested P (F.test n) χ),
        Laws (D1.from_smears (D1.generated F χ k hχ)) u)
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : D2.Covariant μ R J) (frame : ∀ p, D2.NullFrame R p (freq p))
    (sector : D2.Sector S r Ω s)
    (resolution : ∀ᶠ E in 𝓝[>] (0 : ℝ), Nonempty (D2.Resolution (U E) E))
    (joint : ∀ E, 0 < E → Commute s.N (cut E) ∧ Commute s.O (cut E))
    (spectral : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ j m,
      Nonempty (D2.Read μ freq J s Ω (blocks u j m E)))
    (timelike : ∀ j m, (fun E => s.T ((channel j).odd S r E (blocks u j m E) Ω))
      =o[𝓝[>] (0 : ℝ)] (fun E => E^4 * Real.sqrt E)) :
    let T := D1.fzTensor P k χ
    let A := D1.values P T read o k
    let grad := D1.gradients P T read o k
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i x, (U E).orbit (A i E) x =
      cut E * (U (4*E)).orbit (A i (4*E)) x * cut E) →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i,
      Nonempty (TensorBand (U E) (A i E) (fun j => grad j E) E K)) →
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, s.O (A i E Ω) = 0 ∧ s.N (A i E Ω) = 0) ∧
    (∀ i, (fun E => A i E Ω) =o[𝓝[>] (0 : ℝ)] (fun E => E^5)) ∧
    magnitude A =O[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  intro T A grad nested bound
  exact D2.real_tensor ν cov frame sector A grad U channel (weights k)
    (blocks u) resolution nested joint spectral timelike
    (fz_reconstruction P r χ read U u o hk shared) bound

#print axioms XuGap.D12.fz_reconstruction
#print axioms XuGap.D12.fz_vacuum
end XuGap.D12
