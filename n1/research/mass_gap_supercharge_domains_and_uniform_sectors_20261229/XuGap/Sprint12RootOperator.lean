import XuGap.Sprint12SpectralForm

/-!
# Construction of the positive half-power

Use the bounded multipliers √E on [0,n]. The inverse limit of their
compatible graphs is a densely defined positive self-adjoint operator.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : JointSpectrum H)

def rootSymbol (n : ℕ) (p : FourMomentum) : ℂ := Real.sqrt (firstMoment n p)

theorem rootBound (n : ℕ) : BoundedSymbol (rootSymbol n) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (firstMoment_measurable n).sqrt,
    Real.sqrt (max (n:ℝ) 0),fun p => ?_⟩
  rw [rootSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (firstMoment_le _ _)

def rootCut (n : ℕ) : H →L[ℂ] H := T.read (rootSymbol n)

theorem rootHermitian (n : ℕ) (x y : H) :
    ⟪rootCut T n x,y⟫_ℂ = ⟪x,rootCut T n y⟫_ℂ := by
  have hs : (fun p => star (rootSymbol n p)) = rootSymbol n := by
    funext p
    simp [rootSymbol]
  exact (T.starLaw (rootBound n) x y).trans (by rw [hs]; rfl)

theorem rootSquare (n : ℕ) (x : H) : rootCut T n (rootCut T n x) = T.HP n x := by
  have hs : (fun p => rootSymbol n p * rootSymbol n p) = fun p => (firstMoment n p : ℂ) := by
    funext p
    rw [rootSymbol, ← Complex.ofReal_mul, Real.mul_self_sqrt (firstMoment_nonneg _ _)]
  rw [← ContinuousLinearMap.mul_apply, rootCut, ← T.mul (rootBound n) (rootBound n), hs]
  rfl

theorem rootCompress (n m : ℕ) (x : H) :
    T.cut n (rootCut T m x) = rootCut T (min n m) x := by
  have hs : (fun p => energySymbol n p * rootSymbol m p) = rootSymbol (min n m) := by
    funext p
    by_cases hn : p.1 ≤ n <;> by_cases hm : p.1 ≤ m <;>
      simp [energySymbol,rootSymbol,firstMoment,le_min_iff,hn,hm]
  rw [← ContinuousLinearMap.mul_apply, JointSpectrum.cut, rootCut,
    ← T.mul (energySymbol_bounded _) (rootBound m), hs]
  rfl

theorem rootCutProject (n m : ℕ) (x : H) :
    rootCut T n (T.cut m x) = rootCut T (min n m) x := by
  have comm : Commute (rootCut T n) (T.cut m) := T.cut_comm (rootBound n) m
  rw [← ContinuousLinearMap.mul_apply, comm.eq, ContinuousLinearMap.mul_apply,
    rootCompress, min_comm]

def rootGraph : Submodule ℂ (H × H) where
  carrier := {z | ∀ n : ℕ, T.cut n z.2 = rootCut T n z.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy n
    simp only [Prod.fst_add, Prod.snd_add, map_add, hx n, hy n]
  smul_mem' := by
    intro a x hx n
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hx n]

def half : H →ₗ.[ℂ] H := (rootGraph T).toLinearPMap

theorem halfGraphEq : (half T).graph = rootGraph T := by
  apply Submodule.toLinearPMap_graph_eq
  intro p hp h
  have z (n : ℕ) : T.cut n p.2 = 0 := by rw [hp n,h,map_zero]
  have ht := T.cut_tendsto p.2
  simp only [z] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem halfGraph (x y : H) :
    (x,y) ∈ (half T).graph ↔ ∀ n : ℕ, T.cut n y = rootCut T n x := by
  rw [halfGraphEq]
  rfl

theorem halfCut (x : H) (n : ℕ) :
    (T.cut n x,rootCut T n x) ∈ (half T).graph := by
  rw [halfGraph]
  intro m
  rw [rootCompress,rootCutProject]

theorem halfDense : Dense ((half T).domain : Set H) := by
  intro x
  exact mem_closure_of_tendsto (T.cut_tendsto x)
    (Eventually.of_forall fun n => LinearPMap.mem_domain_of_mem_graph (halfCut T x n))

theorem halfClosed : (half T).IsClosed := by
  apply isClosed_of_closure_subset
  intro z hz
  rw [halfGraphEq]
  intro n
  have hc : IsClosed {p : H × H | T.cut n p.2 = rootCut T n p.1} :=
    isClosed_eq ((T.cut n).continuous.comp continuous_snd)
      ((rootCut T n).continuous.comp continuous_fst)
  refine closure_minimal ?_ hc hz
  intro p hp
  rw [halfGraphEq] at hp
  exact hp n

theorem rootPositive (x : H) (n : ℕ) : 0 ≤ (⟪x,rootCut T n x⟫_ℂ).re := by
  rw [rootCut, T.measure (rootBound n)]; unfold rootSymbol; rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun p => Real.sqrt_nonneg _

theorem halfPositive (x : (half T).domain) : 0 ≤ (⟪(x : H),half T x⟫_ℂ).re := by
  have ht := tendsto_const_nhds.inner (𝕜 := ℂ) (x := (x : H)) (T.cut_tendsto (half T x))
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  filter_upwards with n
  change 0 ≤ (⟪(x : H),T.cut n (half T x)⟫_ℂ).re
  rw [(halfGraph T _ _).mp ((half T).mem_graph x) n]
  exact rootPositive T x n

theorem halfSymm : (half T).IsFormalAdjoint (half T) := by
  intro u v
  have hu := (halfGraph T _ _).mp ((half T).mem_graph u)
  have hv := (halfGraph T _ _).mp ((half T).mem_graph v)
  have left : Tendsto (fun n : ℕ => ⟪T.cut n (half T u),(v : H)⟫_ℂ) atTop
      (𝓝 ⟪half T u,(v : H)⟫_ℂ) := (T.cut_tendsto _).inner tendsto_const_nhds
  have right : Tendsto (fun n : ℕ => ⟪(u : H),T.cut n (half T v)⟫_ℂ) atTop
      (𝓝 ⟪(u : H),half T v⟫_ℂ) := tendsto_const_nhds.inner (T.cut_tendsto _)
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => by
    rw [hu,hv,rootHermitian])) right

theorem halfSelfAdjoint [CompleteSpace H] : IsSelfAdjoint (half T) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) ((halfSymm T).le_adjoint (halfDense T))
  intro z hz
  obtain ⟨v,rfl⟩ := (half T).adjoint.mem_graph_iff'.mp hz
  rw [halfGraph]
  intro n
  apply ext_inner_right ℂ
  intro u
  rw [(T.cut_band n).hermitian,rootHermitian]
  obtain ⟨w,hw,he⟩ := (half T).mem_graph_iff.mp (halfCut T u n)
  change (w : H) = T.cut n u at hw
  change half T w = rootCut T n u at he
  rw [← hw,← he]
  exact LinearPMap.adjoint_isFormalAdjoint (halfDense T) v w

end XuGap.Sprint12

#print axioms XuGap.Sprint12.rootBound
#print axioms XuGap.Sprint12.rootHermitian
#print axioms XuGap.Sprint12.rootSquare
#print axioms XuGap.Sprint12.rootCompress
#print axioms XuGap.Sprint12.rootCutProject
#print axioms XuGap.Sprint12.halfGraphEq
#print axioms XuGap.Sprint12.halfGraph
#print axioms XuGap.Sprint12.halfCut
#print axioms XuGap.Sprint12.halfDense
#print axioms XuGap.Sprint12.halfClosed
#print axioms XuGap.Sprint12.rootPositive
#print axioms XuGap.Sprint12.halfPositive
#print axioms XuGap.Sprint12.halfSymm
#print axioms XuGap.Sprint12.halfSelfAdjoint
