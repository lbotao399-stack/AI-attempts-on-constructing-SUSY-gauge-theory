import LocalBounds.Regularized

/-!
# Read a correct root inverse on the shared regularized primitive

The source equations are the angular initial equality, the two
endpoint identifications and the tested outgoing derivative. Only
one timelike read is formed, by applying the bounded map after the
same operator identity.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O B : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Submodule ℂ H} {S : Superalgebra D} {M : PointMultiplet S V τ}
    {T : Orbit V (Op H)} {U : Orbit E (Op H)}
    {L : Finset Chart} {p : Probe L} {v : ℂ} {e s : ℝ}
    {K : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E}
    {G : Momentum → ℝ → ℝ → RayGradient O E Z}
    {F : Displace.Terms E (Op H)}

def Compose.siteGradient (K : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E)
    (G : Momentum → ℝ → ℝ → RayGradient O E Z) (w : Momentum) (e s : ℝ) : Z →ₗ[ℂ] E :=
  K w e s + regularMap (G w e s).word (Displace.stop e)

/-- Raw equalities at a single inverse test. No size or small-o estimates. -/
def Compose.siteMatch (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : PointMultiplet S V τ) (T : Orbit V (Op H)) (U : Orbit E (Op H))
    (K : Momentum → ℝ → ℝ → Z →ₗ[ℂ] E) (G : Momentum → ℝ → ℝ → RayGradient O E Z)
    (p : Probe L) (v : ℂ) (e s : ℝ) (F : Displace.Terms E (Op H)) (d : CompactTransfer) : Prop :=
  ∃ D : MotionLimit O B v F.p F.q (Displace.stop e),
    (G p.w e s).Realizes D p.spinor ∧
    D.U = F.p (K p.w e s p.spinor) + F.q F.Z + F.p F.Y ∧
    D.plus = offsetRead (T.raw e (diag (odd M) p.spinor)) ((1/2:ℝ) • p.w) d ∧
    D.minus = offsetRead (T.raw e (diag (odd M) p.spinor)) (-((1/2:ℝ) • p.w)) d ∧
    F.M = D.M ∧ F.W = D.W ∧
    F.p (K p.w e s p.spinor + ∫ t in (0:ℝ)..Displace.stop e, D.N t) =
      U.read e (diff d (bar p.spinor) p.spinor)
        (K p.w e s p.spinor + ∫ t in (0:ℝ)..Displace.stop e, D.N t)

variable [CompleteSpace E]

theorem Compose.site_identity (he : e ∈ Ioc (0:ℝ) 1) {d : CompactTransfer}
    (hd : Inverse v p.w (atScale p.test e s) d) (data : siteMatch B M T U K G p v e s F d) :
    IntervalIntegrable F.M volume 0 (Displace.stop e) ∧
    ∀ d', Inverse v p.w (atScale p.test e s) d' →
      T.read e (atScale p.test e s) (diag (odd M) p.spinor) -
        U.read e (diff d' (bar p.spinor) p.spinor) (siteGradient K G p.w e s p.spinor) =
      F.error e := by
  obtain ⟨A,matchA,init,plus,minus,hm,hw,hp⟩ := data
  have hb : 0 ≤ Displace.stop e := Real.log_nonneg ((one_le_inv₀ he.1).mpr he.2)
  refine ⟨by rw [hm]; exact A.exactPart.integrable hb,?_⟩
  intro d' hd'
  obtain ⟨_,bound⟩ := T.raw_bound e (diag (odd M) p.spinor)
  have h := A.identity hb
  rw [plus,minus,offsetRead_root d v p.w (T.raw_cont _ _) bound,init] at h
  rw [hd.root] at h
  change offsetRead (T.raw e (diag (odd M) p.spinor)) 0 (atScale p.test e s) - _ = _
  rw [hd'.unique hd,siteGradient,LinearMap.add_apply,regular_motion _ A hb matchA,← hp]
  unfold Displace.Terms.error Displace.Terms.radial
  rw [h,hm,hw,map_add F.p,map_add F.q]
  abel

theorem Compose.site_both (L₀ : Op H →L[ℂ] Two H)
    (he : e ∈ Ioc (0:ℝ) 1) {d : CompactTransfer}
    (hd : Inverse v p.w (atScale p.test e s) d) (data : siteMatch B M T U K G p v e s F d) :
    ∀ d', Inverse v p.w (atScale p.test e s) d' →
      (post L₀ T).read e (atScale p.test e s) (diag (odd M) p.spinor) -
        (post L₀ U).read e (diff d' (bar p.spinor) p.spinor) (siteGradient K G p.w e s p.spinor) =
      (postTerms L₀ F).error e := by
  intro d' hd'
  rw [post_read,post_read,← map_sub,post_error,(site_identity he hd data).2 d' hd']

#print axioms XuGap.Compose.site_identity
#print axioms XuGap.Compose.site_both
end XuGap
