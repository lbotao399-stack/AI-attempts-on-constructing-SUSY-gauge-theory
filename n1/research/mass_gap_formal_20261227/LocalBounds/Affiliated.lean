import LocalBounds.Mollify

/-!
# Closed graphs of local polynomials

Smooth an arbitrary operator in the commutant before using the algebra
of fields on the common smooth domain. A positive margin separates the
two radii. Pass to the limit in both graph coordinates and then repeat
with the adjoint of the bounded operator. No statement about spectral
commutation for an arbitrary self-adjoint extension is used.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Compose
open Continuum (Motion Generators Fields Charges Tests Ops)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000
local notation "Op" H:max => H →L[ℂ] H
local notation "adj" => ContinuousLinearMap.adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Motion s} {g : Generators m}
    {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    (F : Fields m t Λ) (q : Charges g F.grade)
    {A : Ops D} {O : Set Spacetime} {L : Op H} {x : Spacetime} {r R : ℝ}

def Compose.localPoly (O : Set Spacetime) : Subalgebra ℂ (Ops D) :=
  Algebra.adjoin ℂ (F.generators O)

theorem Compose.real_to_poly {A : Ops D} (ha : A ∈ F.localAlgebra O) : A ∈ localPoly F O := by
  have h : F.localAlgebra O ≤ (localPoly F O).restrictScalars ℝ := by
    apply Algebra.adjoin_le
    exact fun _ hx => Algebra.subset_adjoin hx
  exact h ha

private def smoothPart (L : Op H) (maps : ∀ u : D, L u ∈ D) : Module.End ℂ D :=
  (L.toLinearMap.comp D.subtype).codRestrict D maps

omit [CompleteSpace H] in
private theorem graph_unique (A : Ops D) (hd : Dense (D : Set H)) {u : H} {v : D}
    (h : ((v:H),u) ∈ A.closedGraph) : u = (A.act v : H) := by
  apply hd.eq_of_inner_left
  intro w
  have eq := (A.dual_on_graph w _ _ h).trans (A.dual_on_graph w _ _ (A.on_graph v)).symm
  rw [← inner_conj_symm,eq,inner_conj_symm]

private theorem smooth_comm (maps : ∀ u : D, L u ∈ D)
    (comm : ∀ B ∈ F.bounded O, Commute L B) (ha : A ∈ localPoly F O) :
    Commute (smoothPart L maps) A.act := by
  let read : Ops D →ₐ[ℂ] Module.End ℂ D := (Continuum.algebra D).val
  let Z := Subalgebra.centralizer ℂ ({smoothPart L maps} : Set (Module.End ℂ D))
  have h : localPoly F O ≤ Z.comap read := by
    apply Algebra.adjoin_le
    intro Y hy
    change read Y ∈ Z
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    ext v
    exact graph_unique Y s.dense (v := smoothPart L maps v)
      ((Fields.affiliated hy comm).1 _ (Y.on_graph v))
  exact (Subalgebra.mem_centralizer_iff ℂ).mp (show read A ∈ Z from h ha) _ rfl

include q in
private theorem polynomial_unit (gap : r < R) (ha : A ∈ localPoly F (diamond x r))
    (comm : ∀ B ∈ F.bounded (diamond x R), Commute L B) (hl : ‖L‖ ≤ 1) :
    A.Preserves L L := by
  let T := averageAt (vacuum g) L
  have ready : ∀ᶠ n in atTop, width n < R-r :=
    (show Tendsto width atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds (sub_pos.mpr gap))
  have c : IsClosed (A.closedGraph : Set (H × H)) := isClosed_closure
  intro z hz
  have lim (u : H) : Tendsto (fun n => T n u) atTop (𝓝 (L u)) :=
    average_limit (vacuum g) L u
  refine c.mem_of_tendsto ((lim z.1).prodMk_nhds (lim z.2)) ?_
  filter_upwards [ready] with n hn
  have maps := average_domain F q hl n
  have eq := smooth_comm F maps (average_commutes F g comm hn) ha
  have h : A.Preserves (T n) (T n) := by
    apply Ops.preserves_of_core
    intro u
    refine ⟨smoothPart (T n) maps u,rfl,?_⟩
    exact congrArg (fun v : D => (v:H)) (DFunLike.congr_fun eq.eq.symm u)
  exact h z hz

include q in
private theorem polynomial_any (gap : r < R) (ha : A ∈ localPoly F (diamond x r))
    (comm : ∀ B ∈ F.bounded (diamond x R), Commute L B) :
    A.Preserves L L := by
  let k : ℝ := 1 + ‖L‖
  have hk : 0 < k := by unfold k; positivity
  let c : ℂ := (k⁻¹:ℝ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast (inv_ne_zero hk.ne')
  have unit : ‖c • L‖ ≤ 1 := by
    rw [norm_smul c L,show ‖c‖ = k⁻¹ by unfold c; rw [Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hk).le]]
    exact (inv_mul_le_iff₀ hk).mpr (by unfold k; linarith)
  have h : A.Preserves (c • L) (c • L) := polynomial_unit F q gap ha
    (fun B hb => by change c • L * B = B * (c • L); rw [smul_mul_assoc,mul_smul_comm,(comm _ hb).eq]) unit
  intro z hz
  have hm := A.closedGraph.smul_mem c⁻¹ (h z hz)
  simpa only [Prod.smul_mk,ContinuousLinearMap.smul_apply,inv_smul_smul₀ hc] using hm

include q in
theorem Compose.polynomial_graph (gap : r < R) (ha : A ∈ localPoly F (diamond x r))
    (comm : ∀ B ∈ F.bounded (diamond x R), Commute L B) :
    A.Reduces L L := by
  refine ⟨polynomial_any F q gap ha comm,polynomial_any F q gap ha ?_⟩
  intro B hb
  have eq := congrArg adj (comm (adj B) (Fields.bounded_adjoint hb)).eq
  change adj (L.comp (adj B)) = adj ((adj B).comp L) at eq
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at eq
  exact eq.symm

#print axioms XuGap.Compose.real_to_poly
#print axioms XuGap.Compose.polynomial_graph
end XuGap
