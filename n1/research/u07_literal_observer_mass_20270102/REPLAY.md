# Exact arithmetic replay of the scoped source formulas

From the repository root run

```sh
d=n1/research/u07_literal_observer_mass_20270102
sha256sum -c "$d/SOURCES.sha256"
python "$d/check_paths.py"
python "$d/check_mass.py"
python "$d/check_degree_three.py"
```

The recorded finite test results are in CHECK-PATHS.log and
CHECK-MASS.log. The path test uses exact integer and rational
arithmetic, all selected endpoints and tails on six varying-ratio
one-axis instances, and 7,299 literal paths; the four-axis model
is the Cartesian product. The mass test uses exact rational
polynomial arithmetic for 360 positive-mass evaluations across
nullity 0,4,8,12, distinct positive heights and multiple
multiplicities. It also checks 90 exact third charged and second vacuum
coefficients including all listed nullity strata. The degree-three recurrence test uses 114 exact stages of an example
triangular upper recurrence with three genuine lower mass degrees.
It is an arithmetic test only, not an actual physical hit estimate.
These checks are not a replacement for the
analytic all-n, all-ratios and all-height proofs in README.md.
No full native Lean replay or actual all-depth source estimate
is claimed. The development of a new Lean literal first-box
equivalence is ongoing and is not included in this verified
analytical test packet. Existing assessments/index are unchanged.
