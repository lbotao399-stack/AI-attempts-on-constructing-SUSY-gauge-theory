import ChargeLimit.MatrixAdjoint

/-! Commutation of the vacuum matrices without finite rank. For
compact words only the right argument in the matrix coefficient
needs graph bounds. Full words follow by separate continuity. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W) {u v : Word}

lemma odd_matrix (hu : CompactWord u) (ho : Physical.grade u = true) :
    F.matrix u = 0 := by
  apply vanishing
  intro x hx
  obtain ⟨r,hA,hD⟩ := local_word T hu
  have ha := product_adj (kinBase W) u
  have hh := Image.compressed W (u:=x) (v:=x) hx hA ha hD ha.symm
    (F.dual_image u x) (F.image u x) (F.image u x) (F.dual_image u x)
  rw [ho,show sign (true && true) = (-1:ℂ) from rfl,neg_one_mul] at hh
  have hn := congrArg Complex.re hh
  rw [Complex.neg_re] at hn
  let a := project W (F.dual u x)
  let b := F.matrix u x
  change RCLike.re ⟪a,a⟫_ℂ = -RCLike.re ⟪b,b⟫_ℂ at hn
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖] :
    ‖b‖^2 = 0))

lemma compact_commute (hu : CompactWord u) (hv : CompactWord v) :
    Commute (F.matrix u) (F.matrix v) := by
  by_cases he : Physical.grade u = true
  · rw [F.odd_matrix hu he]
    exact Commute.zero_left _
  have h0 := Bool.eq_false_iff.mpr he
  obtain ⟨r,hA,_⟩ := local_word T hu
  obtain ⟨s,hB,_⟩ := local_word T hv
  change F.matrix u * F.matrix v = F.matrix v * F.matrix u
  apply sub_eq_zero.mp
  apply vanishing
  intro y hy
  rw [sub_apply,sub_eq_zero,mul_apply_eq_comp,mul_apply_eq_comp]
  apply ext_inner_left ℂ
  intro x
  have ht := Image.compressed W (u:=x) (v:=y) hy hA (product_adj (kinBase W) u)
    hB (product_adj (kinBase W) v) (F.dual_image u x) (F.dual_image v x)
    (F.image u y) (F.image v y)
  rw [h0,show sign (false && Physical.grade v) = 1 from rfl,one_mul,
    F.dual_inner,F.dual_inner] at ht
  exact ht

lemma commute_closed (v a b : Word) (l : Paper.Field) :
    IsClosed {f | Commute (F.matrix (a ++ (l,f)::b)) (F.matrix v)} :=
  isClosed_eq ((F.continuous_matrix a b l).clm_comp (continuous_const (y:=F.matrix v)))
    ((continuous_const (y:=F.matrix v)).clm_comp (F.continuous_matrix a b l))

theorem commute (u v : Word) : Commute (F.matrix u) (F.matrix v) := by
  obtain ⟨B⟩ := test_family_exists
  refine B.extend_word (fun a => Commute (F.matrix a) (F.matrix v))
    (F.commute_closed v) ?_ u
  intro c
  exact (B.extend_word (fun b => Commute (F.matrix b) (F.matrix (B.decode c)))
    (F.commute_closed _) (fun d => F.compact_commute (B.compact d) (B.compact c)) v).symm

lemma symbol_commute (u : Formal) (v : Word) : Commute (F.symbol u) (F.matrix v) := by
  induction u using atom_induction with
  | hz => rw [map_zero]; exact Commute.zero_left _
  | ha _ _ ih ik => rw [map_add]; exact ih.add_left ik
  | hs z w =>
    rw [map_smul,symbol_ket]
    change (z • F.matrix w) * F.matrix v = F.matrix v * (z • F.matrix w)
    apply ContinuousLinearMap.ext
    intro x
    have h := DFunLike.congr_fun (F.commute w v).eq x
    simp only [mul_apply_eq_comp,smul_apply,map_smul] at h ⊢
    rw [h]

end ChargeLimit.Vacua.Family
