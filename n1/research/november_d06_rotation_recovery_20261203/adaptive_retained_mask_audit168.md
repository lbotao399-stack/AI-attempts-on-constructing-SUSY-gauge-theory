# Independent R168 audit: selected genuine retained submasks

Original Wilson–Majorana D06 Issue #300, PR #303, Renko6626. Native Dot
reviewer adaptive_second_review168; no human refereeing or formalization
claim. Reviewed exact manuscript adaptive_retained_mask168.md, git blob
5697987cba48bf787370d24995f177f8966d15c3, parent
b18b48ca714ddd9d532e386022dbe32c006bfd05. Cross-checked the pinned R167
coherent local cone, R165 effective retained action with its separated
support Hessian, and R154 conditional Bochner proof.

**Conflict geometry and selector.** Each candidate second-direction link
is in at most six faces and touches at most six first edited stars. In any
such star a second color has at most one link per face and hence at most
five other links besides the candidate. The graph degree is therefore
at most 30; deterministic greedy coloring with 31 groups suffices. Any
two links in one group also cannot share a literal Wilson face. Trimming
a predetermined first or second subset does not add any conflict. With
the group fixed, an affected first star depends on no other candidate
coordinate; after isolating the unique term of that star containing the
candidate link, its local cone data depend only on the exterior of the
entire group. Held-only face coefficients have the same property.
The existence test for the cone direction is measurable, since the
direction varies over a compact sphere. Thus the selector depends only
on Y; the adaptive held field fixes Y, the group of successful flags,
and the values at failed links. On every such fiber the actual law is its
conditional Gibbs law, not the law renormalized by any event involving
a coordinate that is still free.

**Strength and joint gap.** The fallback strength test for first stars
touching no good link uses only the adaptive exterior. All other first
stars have norm at least one uniformly in *all* remaining free directions
by the R167 cone. For any fixed values of the other successful links,
the R167 one-link hypotheses therefore still hold on the variable
sphere. The exact pure-gauge marginal factors over those free links
because neither an integrated first star nor a held-only face sees two
of them. The full relative fermion log action is unaltered and its
whole Hessian norm is bounded by H. Removing the block diagonal
changes that bound to at most 2H for the mixed part. The integrated
one-site inequalities and mixed Bochner identities then give
`||Lf||² >= (cβ-2H) sum ||∇_e f||²`; positive conditional elliptic
spectral theory gives a joint c′β diffusion gap on the certified
product, not on an arbitrary second-color fiber. An empty update
has zero conditional variance. The exact update is the conditional
projection for this adaptive held field. A fiber diffusion on the
certified branch and exact projection on the other branch both fix
the held field and are individually stationary and self-adjoint
with the genuine conditional invariant measures; disintegration
proves the same for the glued retained transition. No lift to the
original unretained measure is implicit.

**Exceptional sets.** The fixed-link R167 probability bound applies to
each local cone, so linearity controls the normalized expected missing
density and deterministic weighted sums without a union. The separate
fallback event implies that an actually sampled first star is weak,
because its norm is unchanged anywhere along that adaptive fiber.
The original R154 first-mask union bound applies to that event; it is
not a new union bound over candidate cone failures. Neither calculation
controls arbitrary state-dependent tangent or slow-mode weights.

**Weighted far estimate.** Partition the torus into cells of side
comparable to β² log(2+β), with the comparison length chosen large
enough for the R165 threshold. The near block operator norm of the
mixed Hessian is bounded by 2H before weighting. Far block norms
decay as exp(-c d/β²) after enlarging the fixed near-cell neighborhood.
The log of the weight ratio between two cells is at most λ times
their distance plus O(λ) times the cell diameter. Choose the constant
in λ=c₀′/β² small compared with both the tail exponent and the near
loss. Thus the near weighted row/column price is
O(H exp(Cλ R_c))=o(β), while the far row/column sums converge uniformly
by four-dimensional shell counting. This is a Schur bound on
cell operator norms, not one on absolute fine-link entries. In the
weighted Poisson equation the mixed derivative squares remain
nonnegative; it suffices to use the one-link scalar gaps and absorb
the weighted norm of the mixed Hessian. This verifies the claimed
true conditional spatial screening on the certified adaptive fiber.
For the actual first-retained mass m_x, R165 bounds the whole mixed
mass/link gradient direction norm and its tail on all links beyond
distance D; restriction to selected G can only decrease these norms.
Group support by concentric annuli of cell width and sum the weighted
squared norms, taking lambda smaller than the R165 tail rate. This
gives a polynomial-in-beta bound on the norm weighted from x, with
no fine-lattice cardinality loss. Weighted Poisson integration by
parts only requires this weighted norm for a quasilocal source, not
compact gradient support. The distance triangle inequality places
the exponential separation factor on the other mass gradient.
The unweighted one-site upper bound on the original R163 mass jet
survives taking the exact first conditional mean, even on the weak
branch. Combined with the old first-staple failure estimate it pays
the exceptional contribution to this within-second-fiber
conditional-covariance average. One must not treat identity dynamics
on the weak branch as making the covariance given the original
adaptive held field zero: that interpretation requires the enlarged
held field revealing the new frozen variables, as the revised proof now specifies. The retained held
prediction covariance is still present in the total covariance
tower, and the physical angular covariance remains open.

Independent isolated exact replay:
`python3 -I -B r168_adaptive_review/check_adaptive_fiber168.py`.
Passed 36 ordered F4 color instances on N=4,6,8 (67,776 degree bounds),
124,260 trimmed-star checks, and 256 finite conditional-projection and
fallback fixtures under a non-product law. Script git blob
837acb8951e018e26d80efce5fcebd00c4295dc7. These fixtures corroborate
the geometry and disintegration; they do not establish the analytic
gap or continuum statement.

**Verdict:** accepted within stated certified retained-submask scope;
no D06 source closure or original-marginal transition inferred here.
