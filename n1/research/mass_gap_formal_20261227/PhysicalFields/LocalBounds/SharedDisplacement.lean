import LocalBounds.SiteIdentity
import LocalBounds.ReadCosts

/-!
# One operator family for both displacement conclusions

At each fixed relative scale the same products are used for every
energy. The angular and two-site functions were fixed before the
probe. No estimates on varied fields are assumed.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O B : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Submodule ℂ H} {u : Continuum.Sector D} {m : Continuum.Motion u}
    {g : Continuum.Generators m} {φ : Continuum.Grading u}
    {q : Continuum.Charges g φ} {M : PointMultiplet q.physical V τ}
    {T : Orbit V (Op H)} {U : Orbit E (Op H)}
    {L : Finset Chart} {p : Probe L} {v : ℂ} {A : ℝ}
    {K : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E}
    {G : Momentum → ℝ → ℝ → RayGradient O E Z}
    {R : Op H} {P : ℝ → Products (Op H)} {F : ℝ → ℝ → Displace.Terms E (Op H)}
    {c : Fin 2 → ℂ} {k : Fin 4 → ℂ} [CompleteSpace E]

theorem Compose.shared_displacement (hv : v ≠ 0) (hR : ‖R‖ ≤ 1)
    (comm : ∀ e (he : 0 ≤ e) i, Commute R (q.physical.cutQ q.cut he i) ∧
      Commute R (q.physical.cutBar q.cut he i))
    (move : ∀ e (he : 0 ≤ e) i, Commute R (u.right he (g.π i)))
    (hA : 0 < A) (hc : 4 * (∑ i, ‖c i‖) ≤ A) (hk : 2 * (∑ i, ‖k i‖) ≤ A)
    (hm : ∀ s ∈ Ioc (0:ℝ) 1, (P s).Even s A) (hw : ∀ s ∈ Ioc (0:ℝ) 1, (P s).Odd s A)
    (data : ∀ᶠ e : ℝ in lo, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) 1,
      let D := F s e
      (P s).Reads D e ∧
      ‖D.B D.Z‖ ≤ A * e^3 * √s ∧ ‖D.B D.Y‖ ≤ A * (e^2 * √e) * (s * √s) ∧
      D.q D.Z = dotted q he.1.le c (D.B D.Z) ∧
      (∀ t ∈ Ioc 0 (Displace.stop e), D.q (D.M t) = dotted q he.1.le c (D.B (D.M t))) ∧
      D.p D.Y = partialSum g he.1.le k (D.B D.Y) ∧
      siteMatch B M T U K G p v e s D (undo hv p.w (atScale p.test e s))) :
    Displacement M T U v (siteGradient K G) p ∧
    ((∀ s ∈ Ioc (0:ℝ) 1,
        both R u.Ω (Timelike.EvenRead SU2 2) (fun e => (F s e).B (F s e).Z) ∧
        both R u.Ω (Timelike.HighRead SU2) (fun e => (F s e).B (F s e).Y) ∧
        ∀ r : ℝ, 1 ≤ r →
          both R u.Ω (Timelike.EvenRead SU2 2) ((P s).bs r) ∧
          both R u.Ω (Timelike.EvenRead SU2 2) ((P s).sb r) ∧
          both R u.Ω (Timelike.EvenRead SU2 2) ((P s).ea r) ∧
          both R u.Ω (Timelike.EvenRead SU2 2) ((P s).ae r)) →
      StrictDisplacement M (post (pair R u.Ω) T) (post (pair R u.Ω) U) v
        (siteGradient K G) p) := by
  let J := pair R (u.Ω:H)
  have small : ∀ᶠ e : ℝ in lo, e ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hd := undo_eventually hv p.unit p.test
  constructor
  · refine ⟨4*A^2 + A,by positivity,?_⟩
    filter_upwards [small,hd,data] with e he hdi raw
    intro s hs d hd'
    obtain ⟨read,hz,hy,qz,qm,dy,matchA⟩ := raw he s hs
    obtain ⟨integral,eq⟩ := site_identity he (hdi s hs) matchA
    obtain ⟨h,der,_⟩ := read_costs he hs.1 hA hR (comm _ he.1.le) (move _ he.1.le)
      hc hk (hm s hs) (hw s hs) read hz hy qz qm dy integral
    change ‖T.read e (atScale p.test e s) (diag (odd M) p.spinor) - _‖ ≤ _
    rw [eq d hd']
    exact displace_estimate he hs hA h der
  · intro vac s hs
    obtain ⟨z,y,b⟩ := vac s hs
    let W (e : ℝ) := postTerms J (F s e)
    have aux : ∀ᶠ e in lo, (radialTerms (W e)).Inputs e s A ∧
        (postProducts J (P s)).Reads (W e) e ∧
        ‖(W e).p (W e).Y‖ ≤ A * e * ‖(W e).B (W e).Y‖ := by
      filter_upwards [small,hd,data] with e he hdi raw
      obtain ⟨read,hz,hy,qz,qm,dy,matchA⟩ := raw he s hs
      have hi := (site_identity he (hdi s hs) matchA).1
      obtain ⟨_,_,h,der⟩ := read_costs he hs.1 hA hR (comm _ he.1.le) (move _ he.1.le)
        hc hk (hm s hs) (hw s hs) read hz hy qz qm dy hi
      exact ⟨h,post_reads J read,der⟩
    have est := displace_little (D := W) hA (aux.mono fun _ a => a.1)
      (aux.mono fun _ a => a.2.1) (aux.mono fun _ a => a.2.2) (fixed_radius b)
      (even_pair z) (high_pair y)
    refine ⟨fun e => (W e).error e,est,?_⟩
    filter_upwards [small,hd,data] with e he hdi raw
    intro d hd'
    obtain ⟨_,_,_,_,_,_,matchA⟩ := raw he s hs
    exact (site_both J he (hdi s hs) matchA d hd').symm

#print axioms XuGap.Compose.shared_displacement
end XuGap
