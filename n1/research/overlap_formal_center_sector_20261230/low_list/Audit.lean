import Bridge

namespace LowList

-- A zero singular value, a tie at the cut, and a strictly larger final σ.
def fixture : List Row := [(5,0), (4,3), (3,3), (2,7)]
example : clip [] = 1 ∧ weighted 0 0 [] = 1 := by decide
example : clip fixture = 420 ∧ cut fixture = 3 := by decide
example : (List.range 5).map (split fixture) = [0,315,420,420,120] := by decide
example : weighted 1 2 fixture = 5160 ∧ clip (scale 1 2 fixture) = 2520 := by decide
example : weighted 0 2 fixture = 0 := by decide
example : clip [(8,0),(5,0)] = 40 ∧ split [(8,0),(5,0)] 0 = 0 := by decide

-- Without single crossing, all feasible splits can strictly underestimate clipping.
theorem no_crossing_example :
    let bad : List Row := [(1,3),(5,0)]
    clip bad = 15 ∧ (List.range 3).map (split bad) = [0,0,5] := by decide

example : G [0,1,4,9] 1 2 = 396 := by decide
example : G [0,1,4,9] 1 (-2) = 28 := by decide
example : G [0,1,4,9] 2 (-4) = 11088 := by decide
example : G [0,1,4,9] 2 3 = 19152 := by decide
example : G [0,1,4,9] 2 3 = E [0,1,4,9] 1 (-3) ^ 2 + 3 * O [0,1,4,9] 1 (-3) ^ 2 := by decide
example : G [0,1,4,9] 1 0 = 0 ∧ G [] 1 0 = 1 := by decide
example : G [-1,3,7] 1 0 = -21 := by decide

example : (List.range 5).map (coeff 2 fixture) = [0,3969,963,67,1] := by decide
example : massPower 2 fixture = 740025 := by decide
example : massPower 4 fixture = 106553120625 := by decide
example : clip (scale 2 1 fixture) = 3360 := by decide
example : clip fixture ^ 2 ≤ massPower 2 fixture ∧
    massPower 2 fixture ≤ 5 * clip (scale 2 1 fixture) ^ 2 := by decide

example : massPower 2 [(1,10),(100,10)] = 20200 ∧
    clip [(1,10),(100,10)] ^ 2 = 1000000 := by decide
example : coeff 2 [(9,0),(5,0),(0,1)] 0 = 0 ∧
    coeff 2 [(9,0),(5,0),(0,1)] 1 = 0 ∧
    coeff 2 [(9,0),(5,0),(0,1)] 2 = 1 ∧
    coeff 2 [(9,0),(5,0),(0,1)] 3 = 1 ∧
    coeff 2 [(9,0),(5,0),(0,1)] 4 = 0 := by decide
example : evalThrough 4 [(3,0),(1,2),(0,3)] 5 8 = 9030 := by decide
example : (evalThrough 4 [(3,0),(1,2),(0,3)] 5 3 : Int) =
    E [0,2,3] 2 (-5) ^ 2 + (5 : Int) * O [0,2,3] 2 (-5) ^ 2 := by decide

end LowList

#print axioms LowList.Row
#print axioms LowList.product
#print axioms LowList.clip
#print axioms LowList.split
#print axioms LowList.Sorted
#print axioms LowList.Crossing
#print axioms LowList.sorted_crossing
#print axioms LowList.split_zero
#print axioms LowList.split_succ
#print axioms LowList.sigma_le_clip
#print axioms LowList.sigma_eq_clip
#print axioms LowList.clip_pos
#print axioms LowList.split_le
#print axioms LowList.cut
#print axioms LowList.cut_le
#print axioms LowList.cut_eq
#print axioms LowList.clip_is_max
#print axioms LowList.sumTo
#print axioms LowList.sumTo_mono
#print axioms LowList.term_le_sumTo
#print axioms LowList.sumTo_mul
#print axioms LowList.weight
#print axioms LowList.geom
#print axioms LowList.weighted
#print axioms LowList.geom_succ
#print axioms LowList.geometric
#print axioms LowList.upper
#print axioms LowList.lower
#print axioms LowList.upper_sharp
#print axioms LowList.squeeze
#print axioms LowList.scale
#print axioms LowList.scale_sorted
#print axioms LowList.scale_sigma
#print axioms LowList.scale_split
#print axioms LowList.scaled_lower
#print axioms LowList.common_scale
#print axioms LowList.dropProd
#print axioms LowList.coeff
#print axioms LowList.coeff_zero
#print axioms LowList.coeff_over
#print axioms LowList.coeff_lower
#print axioms LowList.drop_step
#print axioms LowList.coeff_upper
#print axioms LowList.massTerm
#print axioms LowList.massPower
#print axioms LowList.massTerm_lower
#print axioms LowList.massTerm_upper
#print axioms LowList.sumTo_const
#print axioms LowList.mass_squeeze
#print axioms LowList.G
#print axioms LowList.parts
#print axioms LowList.E
#print axioms LowList.O
#print axioms LowList.intSquare
#print axioms LowList.intDoublePow
#print axioms LowList.diffSquares
#print axioms LowList.graeffe
#print axioms LowList.parts_eval
#print axioms LowList.stepNorm
#print axioms LowList.graeffe_parts
#print axioms LowList.intProduct
#print axioms LowList.G_zero
#print axioms LowList.G_one_zero
#print axioms LowList.evalThrough
#print axioms LowList.eval_zero_idx
#print axioms LowList.eval_next
#print axioms LowList.eval_cons
#print axioms LowList.eval_to_G
#print axioms LowList.eval_doubled
#print axioms LowList.fixture
#print axioms LowList.no_crossing_example
