import ChargeLimit.WhitneyLift

/-! The curl of the interpolated links is one quarter of the coarse
curl interpolated only along the two transverse directions. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma lo_high (h : i ≠ j) (b : Bit) : lo (hi b i) j = hi (lo b j) i :=
  Function.update_comm h _ _ _

lemma blend_sub (f g : Scalar N) (x : Sites N) (b : Bit) :
    blend (f-g) x b = blend f x b - blend g x b := by
  simp only [blend,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]

lemma blend_delta (f : Scalar N) (x : Sites N) (b : Bit) (i : Fin 4) :
    blend (diff i f) x b = blend f (x+unitStep i) b - blend f x b := by
  simp only [blend,diff,Finset.sum_sub_distrib,sub_div,
    add_right_comm x (offset _ : Sites N) (unitStep i)]

theorem direction (A : Edges N) (x : Sites N) (b : Bit) (h : i ≠ j) :
    diff i (up A j) (node x b) = blend (diff i (A j)) x (lo (lo b j) i) / 4 := by
  rw [diff,up_node,blend_delta]
  cases he : b i with
  | false =>
    have e := lo_eq (b:=lo b j) (i:=i) (by rw [lo_ne h,he])
    rw [step_lo x he,up_node,lo_high h,midpoint,e]
    ring
  | true =>
    have e := hi_eq (b:=lo b j) (i:=i) (by rw [lo_ne h,he])
    have hm := midpoint (A j) x (lo b j) i
    rw [e] at hm
    rw [step_hi x he,up_node,lo_comm b i j,hm]
    ring

theorem curl_up (A : Edges N) : curl (up A) = spread (curl A) := by
  funext i j y
  obtain ⟨⟨x,b⟩,rfl⟩ := (cells N).surjective y
  rw [cells_apply,spread_node]
  by_cases h : i = j
  · subst j
    rw [diag,diag]
    simp [blend]
  change diff i (up A j) _ - diff j (up A i) _ =
    blend (diff i (A j) - diff j (A i)) x _ / 4
  rw [direction A x b h,direction A x b (Ne.symm h),blend_sub,lo_comm b j i,sub_div]

end ChargeLimit.Whitney
