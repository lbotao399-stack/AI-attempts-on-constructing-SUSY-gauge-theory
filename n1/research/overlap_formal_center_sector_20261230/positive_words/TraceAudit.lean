import Trace

open PolarTrace

-- Three mixed lines of common denominator 5. The mass polynomial is
-- m^3 (1 + 4m²) (2 + 3m²) (4 + m²) / 125.
private def mix : List Quartet := [(1,4),(2,3),(4,1)]

example : (List.range 11).map (mass 3 mix) = [0,0,0,8,0,46,0,59,0,12,0] := by decide
example : word 2 1 mix 2 1 = 8 ∧ word 2 1 mix 3 2 = 46 ∧
    word 2 1 mix 4 3 = 59 ∧ word 2 1 mix 5 4 = 12 := by decide
-- Correct total degree, wrong signed index.
example : word 2 1 mix 2 3 = 0 ∧ mass 3 mix 5 = 46 := by decide
-- Correct signed index, but too few or too many lines.
example : word 2 1 mix 1 0 = 0 ∧ word 2 1 mix 6 5 = 0 := by decide
example : word 0 3 mix 0 3 = 8 ∧ word 1 2 mix 0 3 = 0 := by decide
example : word 0 1 mix 1 2 = 46 ∧ word 1 1 mix 1 1 = 8 := by decide
example : word 0 1 [] 0 0 = 0 ∧ word 0 1 [] 0 1 = 1 := by decide
example : word 0 0 [(0,1),(1,0)] 0 0 = 0 ∧ word 0 0 [(0,1),(1,0)] 1 1 = 1 := by decide
#print axioms PolarTrace.Quartet
#print axioms PolarTrace.mass
#print axioms PolarTrace.word
#print axioms PolarTrace.mass_below
#print axioms PolarTrace.mass_above
#print axioms PolarTrace.trace_eq
#print axioms PolarTrace.trace_indicator
#print axioms PolarTrace.word_support
#print axioms PolarTrace.leading
#print axioms PolarTrace.single
#print axioms PolarTrace.mass_leading
#print axioms PolarTrace.mass_single
#print axioms PolarTrace.zero_left
#print axioms PolarTrace.one_left
