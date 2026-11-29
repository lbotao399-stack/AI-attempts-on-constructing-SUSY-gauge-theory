# Verification scope

The analytic result is the full-lattice character remainder bound in
`contracted_gauge_remainder.md`, equations (8), (16), and (16b), together
with its source and two-history consequences. It uses the original
coupling and is uniform in the original mass window. It does not evaluate
a physical signed source integral or prove the requested tuning criterion.

The exact replay command is:

```sh
python3 -I -B tail/verify_contracted_gauge_remainder.py
```

Run it from the packet root. Default execution is read-only.
`--write-certificate` writes the declared JSON receipt.

Four grouped checks passed, containing 8,362 internal assertions:

| Group | Scope |
|---|---|
| Pinned inputs | PR #229 commit/tree constants, exact input byte counts, SHA-256 and Git blob hashes |
| Disjoint temporal geometry | Independent periodic incidence enumerations for periods 3 and 6, each selected edge's six incident plaquettes, and exact original period-36 batch counts |
| Product and trajectory bounds | Signed product telescoping, positive difference-of-powers evaluation, rational trajectory constants, and the three-contraction norm identity on two independent finite probability histories |
| Compatible six-staple remainder | Complete six-plaquette products on compatible local original-star data; exact direct-squaring versus three-term contraction coefficients through order six; independent spin-one character check of the leading coefficient |

The six-staple check contains no physical source. Its additional polynomial
source multiplier is expressly an auxiliary check of the conditional
remainder operation. It is not a substitute for either original spinor
readout, the complete Pfaffian, or the original separated-cut integral.
Its coupling-series coefficients are not evaluated physical endpoints.

The analytic proof applies the full conditional Haar tensor to the complete
original source polynomials, including their singular retained charts.
The original thermal arcs, current normalization, signed mixed families,
and contacts are retained in those expressions. Their remaining gauge
contractions are not executed by this checker.

Of the four declared groups, three are finite exact scientific checks
and one checks input provenance. None is formal verification of the
all-period theorem, external peer review, or evidence of an acceptance
increment. Current separately attributed analytic review is recorded
under the packet's reviews directory. No ledger file is edited.
