import LocalBounds.Pair
import LocalBounds.Displace

/-!
# A single displacement read and its bounded linear images

The timelike and adjoint columns will be read after the operator
identity. In particular they do not have independent radial data.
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

variable {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {e s A : ℝ} {F : Displace.Terms E H} {P : Products H}

def Compose.postTerms (L : H →L[ℂ] K) (D : Displace.Terms E H) : Displace.Terms E K where
  B := L.comp D.B
  p := L.comp D.p
  q := L.comp D.q
  Z := D.Z
  M := D.M
  Y := D.Y
  W := L D.W

def Compose.postProducts (L : H →L[ℂ] K) (D : Products H) : Products K where
  bs r u := L (D.bs r u)
  sb r u := L (D.sb r u)
  ea r u := L (D.ea r u)
  ae r u := L (D.ae r u)
  asig r u := L (D.asig r u)
  siga r u := L (D.siga r u)

theorem Compose.post_error (L : H →L[ℂ] K) (D : Displace.Terms E H) (t : ℝ) :
    (postTerms L D).error t = L (D.error t) := by
  unfold Displace.Terms.error
  rw [map_sub L,map_add L]
  rfl

theorem Compose.post_motion (L : H →L[ℂ] K) (D : Products H) (r u : ℝ) :
    (postProducts L D).m r u = L (D.m r u) := by
  have smul (c : ℝ) (x : H) : L (c • x) = c • L x := (L.restrictScalars ℝ).map_smul c x
  unfold Products.m
  rw [smul,map_add,map_sub,map_add]
  rfl

theorem Compose.post_reads (L : H →L[ℂ] K) (h : P.Reads F e) :
    (postProducts L P).Reads (postTerms L F) e := by
  refine ⟨fun t ht => ?_,?_⟩
  · rw [post_motion,← h.1 t ht]
    rfl
  · change L F.W = L (P.asig e⁻¹ 1) + L (P.siga e⁻¹ 1)
    rw [h.2,map_add]

theorem Compose.post_even (L : H →L[ℂ] K) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (h : P.Even s A) : (postProducts L P).Even s A := by
  have le (c : ℝ) (x : H) : ‖c • L x‖ ≤ ‖c • x‖ := by
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _)
  intro r u hr hu
  obtain ⟨a,b,c,d⟩ := h r u hr hu
  exact ⟨(le _ _).trans a,(le _ _).trans b,(le _ _).trans c,(le _ _).trans d⟩

theorem Compose.post_odd (L : H →L[ℂ] K) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (h : P.Odd s A) : (postProducts L P).Odd s A := by
  have le (c : ℝ) (x : H) : ‖c • L x‖ ≤ ‖c • x‖ := by
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _)
  intro r u hr hu
  obtain ⟨a,b⟩ := h r u hr hu
  exact ⟨(le _ _).trans a,(le _ _).trans b⟩

variable {V G : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [CompleteSpace K]

theorem Compose.post_read (L : Op G →L[ℂ] K) (T : Orbit V (Op G)) (t : ℝ)
    (f : CompactTransfer) (z : V) : (post L T).read t f z = L (T.read t f z) := by
  obtain ⟨_,h⟩ := T.raw_bound t z
  have hi := offsetRead_integrable f _ 0 (T.raw_cont t z) h
  change offsetRead _ _ _ = L (offsetRead _ _ _)
  unfold offsetRead
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  rfl

#print axioms XuGap.Compose.post_error
#print axioms XuGap.Compose.post_motion
#print axioms XuGap.Compose.post_reads
#print axioms XuGap.Compose.post_even
#print axioms XuGap.Compose.post_odd
#print axioms XuGap.Compose.post_read
end XuGap
