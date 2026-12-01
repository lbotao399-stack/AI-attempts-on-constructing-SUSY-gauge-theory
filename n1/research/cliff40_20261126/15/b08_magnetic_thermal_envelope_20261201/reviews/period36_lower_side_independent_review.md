# Independent review: the period36 lower-side obstruction

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Distinct internal AI reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_audit`. Author: `/root/negative_endpoint`.
Issue149, task `cliff40-15`, original Wilson–Majorana B08.3.
Continuation input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.
Ordered source input: PR207, `375d6163f41b28920b69e719b300b5aaa38eb3a5`.

**Decision:** accept the stated fixed-period, sufficiently small positive
coupling obstruction and the complete interval replay. No new score.
The result does not determine the physical sign at K0 equal to one and
does not disprove the original asymptotic residual construction.

## 1. Artifacts and exact imported theorem scope

The final author files read and replayed are:

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `period36_lower_side_and_small_coupling_obstruction.md` | 9471 | `264d0e2f5916763b2b64f4876a10b1d47fca4bb452cd304d5e9a0f0c1a5c8d94` |
| `verify_period36_original_lower_side.py` | 9731 | `b0f55aaf366ac1a1b60673c38f975e5068708af421ff69cdc700e733733f861c` |
| `period36_original_lower_side_receipt.json` | 2761 | `3955c4b0f3b454ead7ade8bdf6ee0c0979fb32552204fc0ba1f6462b4ce8c666` |

I separately fetched and read these exact PR207 sources:

| Source | Git blob | Used statement |
|---|---|---|
| `b08_center_ward_20261128/reviews/finite_ward_endpoints.md` | `d8e4c84c8d328bdd0ca8b14bd151ef2d08e9bece` | Full-cap derivative bounds, lower-endpoint sign, and fixed-period C1 passage to positive coupling |
| `b08_physical/determinant/all_period_reference_determinant.md` | `c239929abce5b30522320ee2889c30b3a3b1fab8` | Six complete rows, both thermal images, complete spatial zero mode, positive reference determinant and equation(28) |
| `b08_physical/determinant/sources/compact_ward_root.md` | `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5` | Section1 explicitly gives uniform convergence with fixed mass derivatives on the compact original cap at fixed period |

The imported convergence is uniform in mass at fixed N. It has no
quantitative coupling radius suitable for substituting K0 equal to one,
and no uniformity as N grows is imported. The proof respects those
limitations. This bounded review does not reconstruct the complete
earlier compact-residue analysis.

## 2. Independent review of the interval calculation

The checker enumerates all46656 spatial grid labels before collecting
equal reflection/permutation orbits. The multiplicities sum exactly
to36 cubed. It removes only the zero label from that nonzero-mode loop
and includes its complete original formula separately. The harmonic
normalization is12/N to the fourth; each nonzero mode retains12/N
cubed. Both original temporal images are retained at times11,12,13.

The scalar row formulas agree term by term with the source's complete
six-row table. In particular the electric/magnetic mixed term has its
original positive sign in the full second current row and first
undifferentiated T row. The program forms all centered differences
from the actual neighboring-time expressions; it sums each complete
row before forming either product in the numerator and determinant.
Thus the two independently integrated factors are not replaced by a
single-mode or single-history product.

I checked the outward arithmetic: rational conversion uses floor and
ceiling integer division; multiplication encloses all four corners;
reciprocal reverses endpoints and rejects intervals containing zero;
integer square roots enclose the positive root. Machin's identity uses
alternating-series bounds for each inverse tangent. The cosine Taylor
remainder is bounded using the complete derivative bound on a real
angle less than22/7. These bounds concern elementary scalar functions;
they are not truncations of the physical source or momentum family.

I ran

```sh
python3 -I -B verify_period36_original_lower_side.py
```

and saved `period36_lower_side_independent_replay.json` in this review
directory. It is byte-identical to the author's saved receipt. Both
the complete reference numerator and determinant have strictly positive
rational lower endpoints. Their quotient obeys

\[
\frac{11953691203986458236592564421670}{10^{35}}
<\mathfrak m_{36,0}(-1/2592)
<\frac{11953691203986458236592564421671}{10^{35}}.
\]

This independently reproduces the inherited wider enclosure between
119/10 to the sixth and120/10 to the sixth. The higher precision earns
no extra completion credit.

## 3. Whole-cap determinant floor

The reductions of the published determinant bound are valid throughout
the original cap. The mass logarithm is bounded using

\[
|\log(1+m)|\le\frac1{2591}.
\]

Substitution of pi less than22/7 gives the exact total exponent bound

\[
\frac{1876912}{126959}<15.
\]

The remaining prefactor has the correct arithmetic:

\[
\frac{1152(2/3)\,4}{(5/4)^2\,36^9}
=\frac{49152}{25\cdot36^9}.
\]

Using e less than three therefore gives the strict reference floor

\[
\delta_{36,0}(m)>
\frac{49152}{25\cdot3^{15}\cdot36^9}
=\frac1{400\cdot3^{32}}.
\]

The source's derivative bound49/50 less than the mass derivative
less than53/50 makes the reference quotient strictly increasing on
the entire cap. Consequently its lower-side value controls its
whole-cap minimum and

\[
\mathfrak m_{36,0}(m)>\frac{119}{10^6},
\qquad
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
>\frac{119}{400000000\cdot3^{32}}.
\]

The derivative bound is explicitly inherited; the new checker does not
claim to independently evaluate the derivative on a mass interval.

## 4. Interacting consequence and its exact quantifiers

Uniform convergence of all six rows divided by g squared implies
uniform convergence of their product differences divided by g to
the fourth. The strictly positive reference determinant floor permits
uniform division. Choosing one sufficiently small positive coupling
threshold at the fixed period36 simultaneously gives

\[
\delta_{36}(m,g)>\frac{g^4}{800\cdot3^{32}},
\qquad
\mathfrak m_{36}(m,g)>\frac{119}{2000000}
\]

throughout the cap. Multiplying these two positive bounds yields

\[
\frac{P_{36}(m,g)}{Z_{36}(m,g)^2}
>\frac{119g^4}{1600000000\cdot3^{32}}.
\]

The denominator1600000000 is correct. For the running-family member
at N equal to36, substituting g squared equal to K0/log36 preserves
all source normalizations and gives exactly the note's equation(9).
There is a positive interval of K0 adjoining zero for which this
conclusion holds. The imported theorem supplies no explicit width for
that interval.

Therefore a method that attempts to prove the declared negative
lower-side supplier at every N at least36 merely by taking K0
sufficiently small cannot succeed: its first required cutoff has the
opposite strict sign in that regime. The actual claim at K0 equal to
one remains undecided. Removing the first cutoff or changing the
family would require a separate scope decision and is not done here.

The absence of an exact root at finitely many fixed periods also does
not, by itself, refute the original asymptotic residual criterion,
whose N-scaled limit concerns sufficiently large required cutoffs.
The author's final note correctly avoids that stronger conclusion.

The reflection observation is an attributed inherited scope check:
mass reflection changes the mass domain and spatial sink weights,
and the even-degree positive-leading numerator has a positive far
negative tail. It does not generate the missing negative lower sign.

Signed: `/root/scope_audit`, distinct internal AI review; zero new credit.
