import ChargeLimit.WhitneyShifts
import ChargeLimit.WhitneyKinetic

/-! Translations of the unique minimizing curvature and the fine interpolation error. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def twin (k : Fin 4) : Sites N := unitStep k + unitStep k
def stepEdges (A : Edges N) (k : Fin 4) := slide A (unitStep k) - A

lemma slide_min (A : Edges N) (k i j : Fin 4) :
    minimizing N (slide A (unitStep k)) i j =
      translate (minimizing N A i j) (twin k) := by
  obtain ⟨u,hu,he⟩ := attained A
  have hd : down (slide u (twin k)) = slide A (unitStep k) := by
    rw [slide_down u (unitStep k) _ (fun x => by rw [site_twice,twin,add_assoc]),hu]
  have hmin := (equality hd).mp (by rw [slide_energy,shift_schur,(equality hu).mpr he])
  rw [← hmin,slide_curl,he]

lemma spread_step (F : Faces N) (k i j : Fin 4) :
    spread (fun p q => diff k (F p q)) i j =
      translate (spread F i j) (twin k) - spread F i j := by
  funext y
  obtain ⟨⟨x,b⟩,rfl⟩ := (cells N).surjective y
  rw [cells_apply,Pi.sub_apply,translate,twin,← add_assoc,← double,spread_node,
    spread_node,spread_node,blend_delta]
  ring

lemma curl_step (A : Edges N) (k : Fin 4) :
    curl (stepEdges A k) = fun i j => diff k (curl A i j) := by
  rw [stepEdges,curl_sub]
  funext i j
  rw [Pi.sub_apply,Pi.sub_apply,slide_curl]
  rfl

theorem defect_step (A : Edges N) (k i j : Fin 4) :
    defect (stepEdges A k) i j =
      translate (defect A i j) (twin k) - defect A i j := by
  rw [defect,curl_step,Pi.sub_apply,Pi.sub_apply,spread_step,stepEdges,map_sub]
  funext y
  simp only [Pi.sub_apply,slide_min,defect,translate]
  ring

end ChargeLimit.Whitney
