import ChargeLimit.Insertions
import ChargeLimit.Countable

/-! Separate continuity with any fixed polynomial before the slot
that varies. The unbounded factors are moved to test bras before
applying the uniform boundedness estimate. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit

theorem continuous_cost (s : Finset (ℕ × ℕ)) : Continuous (cost s) :=
  continuous_finsetSum _ fun m _ => (schwartz_withSeminorms ℂ X ℂ).continuous_seminorm m

theorem strong_test {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (F : Test →ₗ[ℂ] D) (hw : ∀ v, Continuous fun f => ⟪v,F f⟫_ℂ) : Continuous F := by
  obtain ⟨k,C,_,s,h⟩ := uniform_cost (fun _ => F) (fun _ => hw)
    (fun _ => Growth.const _)
  rw [continuous_iff_continuousAt]
  intro f
  have ht : Continuous fun g : Test => C * length 0 ^ k * cost s (g-f) :=
    continuous_const.mul ((continuous_cost s).comp (continuous_id.sub continuous_const))
  have he := ht.tendsto f
  simp only [sub_self,cost,map_zero,Finset.sum_const_zero,mul_zero] at he
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ he
  intro g
  simpa only [cost,map_sub] using h (g-f) 0

namespace Physical
variable {T : QuantumTheory} {A B : Op T}

/-- Continuity in each of the graph seminorms given by operators that
have a formal adjoint on the chosen domain. -/
def Regular (u : Test → T.domain) : Prop :=
  ∀ P P' : Op T, Adj P P' → Continuous fun f => (P (u f):T.H)

namespace Regular
variable {u v : Test → T.domain}

lemma continuous (hu : Regular u) : Continuous fun f => (u f:T.H) :=
  hu 1 1 (Adj.one T)

lemma apply (hu : Regular u) (hA : Adj A B) : Regular fun f => A (u f) :=
  fun _ _ hp => hu _ _ (hp.mul hA)

lemma add (hu : Regular u) (hv : Regular v) : Regular fun f => u f + v f := by
  intro P P' hp
  simp only [map_add,Submodule.coe_add]
  exact (hu P P' hp).add (hv P P' hp)

lemma sub (hu : Regular u) (hv : Regular v) : Regular fun f => u f - v f := by
  intro P P' hp
  simp only [map_sub,Submodule.coe_sub]
  exact (hu P P' hp).sub (hv P P' hp)

lemma scale (hu : Regular u) (z : ℂ) : Regular fun f => z • u f := by
  intro P P' hp
  simp only [map_smul,Submodule.coe_smul]
  exact (hu P P' hp).const_smul z

end Regular

lemma regular_field (W : SectorBase T) (l : Paper.Field) (v : T.domain) :
    Regular fun f => T.field l f v := by
  intro P P' hP
  let F := P.comp (insertion (kinBase W) [] l v)
  have h (u : T.domain) : Continuous fun f => ⟪u,F f⟫_ℂ := by
    have he (f : Test) : ⟪u,F f⟫_ℂ = ⟪(P' u:T.H),(T.field l f v:T.H)⟫_ℂ :=
      (hP u _).symm
    simp_rw [he]
    exact W.tempered _ _ _
  exact continuous_subtype_val.comp (strong_test F h)

lemma continuous_mirror : Continuous mirror :=
  (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous

lemma continuous_dagger (W : IsWightman T) (l : Paper.Field) (v : T.domain) :
    Continuous fun f => (dagger T l f v:T.H) := by
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul]
  exact continuous_finsetSum _ fun m _ =>
    ((regular_field W m v).continuous.comp continuous_mirror).const_smul _

lemma regular_word (W : IsWightman T) (a b : Word) (l : Paper.Field) :
    Regular fun f => vec (kin W) (a ++ (l,f)::b) := by
  simp only [vec,product_append,product,Module.End.mul_apply]
  exact (regular_field W l _).apply (product_adj (kin W) a)

def OperatorPath (F : Test → Op T) : Prop := ∀ v, Regular fun f => F f v

namespace OperatorPath
variable {F G : Test → Op T}

lemma action (h : OperatorPath F) (hA : Adj A B) (s : ℂ) :
    OperatorPath (fun f => δ A (F f) s) := by
  intro v
  exact ((h v).apply hA).sub ((h (A v)).scale s)

lemma add (h : OperatorPath F) (g : OperatorPath G) : OperatorPath (fun f => F f + G f) :=
  fun v => (h v).add (g v)

end OperatorPath

lemma regular_twice (W : IsWightman T) (J K : Current T) (n : ℕ) (l : Paper.Field) :
    OperatorPath (doubleAt (J.J standard) (K.J standard) n l) := by
  have h : OperatorPath (T.field l) := regular_field W l
  have he (C : Current T) (m : ℕ) : ∃ B, Adj (C.J standard m) B :=
    (C.odd 3).adjoint (kin W) _
  obtain ⟨_,hi⟩ := he J (innerIndex n)
  obtain ⟨_,ki⟩ := he K (innerIndex n)
  obtain ⟨_,hj⟩ := he J (outerIndex n)
  obtain ⟨_,kj⟩ := he K (outerIndex n)
  let s := sign (parity l)
  exact ((h.action ki s).action hj (-s)).add ((h.action hi s).action kj (-s))

lemma continuous_drift_slot (W : IsWightman T) (k : Fin 4 → ℂ) (l : Paper.Field)
    (u v : T.domain) :
    Continuous fun f => drift k (T.field l f) (dagger T l f) u v := by
  simp only [drift,fun f => flipped_eq W k (dagger T l f u) v]
  exact ((continuous_momentumForm k u).comp (regular_field W l v).continuous).sub
    ((continuous_flipped k v).comp (continuous_dagger W l u))

lemma continuous_variation (W : IsWightman T) (w : ℂ) (α : Fin 2) (b : Bool)
    (u v : T.domain) : Continuous fun f => variation T w α b f u v := by
  cases b
  · exact continuous_const
  simp only [variation,if_true]
  apply Continuous.const_mul
  iterate 3
    apply continuous_finsetSum
    intro _ _
  exact (W.tempered _ _ _).const_mul _

end Physical
end ChargeLimit
