# Two observed October links: exact equal-offset channel and shared-tag obstruction

Pins: native October YM `b379615f559643d30b49fb2e05e1efb83d755fc8`
`YM/RG/Block.lean` lines 35–73 (frames, connector, prediction, all-tag
likelihood, central noise); `chosen` and `noise_mass`. `YM/RG/Patch.lean`
lines 82–101 (roll convolution) and 153–185 (center-normalized frame,
prediction and its mass). For why this transport is read by spin-only
coarse moments, SUSY W1 `f01793f6d1f7635210d5a1b0de8629b5596e675c`,
`n1/research/october_route_20261125/w1_body_soul/README.md` §3 and N15 §1.4.

Let e=ab, f=bc be distinct consecutive positively oriented coarse bonds
with distinct endpoints. Write the three frame tags r=(r_a,r_b,r_c), and
let F_e be the indicator of the native fallback branch (not usesBest),
and F_f likewise. For fixed fine U and fixed r, each edge uses independent
bond tags. Consecutive observed adjoint links after exact noise integration
give λ² times the ordered matrix product of their predictions. The same
site tag r_b is used in both factors, never drawn twice.

## Exact native part: condition on the equal-offset channel, not a rewritten kernel

When both edges use fallback, their independently drawn offsets x,y
each have the same native mass w; no uniform replacement. On x=y their
predictions multiply exactly as

    [H_a(x) T_e(x) H_b(x)^(-1)] [H_b(x) T_f(x) H_c(x)^(-1)]
      = H_a(x) T_e(x) T_f(x) H_c(x)^(-1).

Transport T_f is evaluated in the frame centered at b, as in the native
connector. Thus at fixed r, this actual portion of the unconditional path
moment is

    λ² F_e(U,r)F_f(U,r) Σ_x w(x)²
             Ad[H_a(x) T_e(x) T_f(x) H_c(x)^(-1)].

For each fixed r in the both-fallback stratum the equal-offset probability
is s=Σ w². For the full joint draw its mass is s×Pr(both fallback | U).
Do NOT drop variation of r_b in branch-selection indicators: even on the
equal-offset part, r_b can control which tags are in the stratum. The
remaining terms are x≠y or one/both best branches; the simple cancellation
need not hold there.

For L=3, native offsets are J sums of independent uniforms on
{-1,0,1}⁴. The collision probability is exact:

    s = ( CT[(z^(-1)+1+z)^(2J)] / 3^(2J) )^4.

For the source minimum J=4, the central coefficient is 1107 and
s=(41/243)^4. This is an algebraic control on a branch-stratified portion,
not a proof that the actual fallback stratum has positive mass on a
particular Wilson field. No dropping of other strata.

## Exact matrix diagnostic: shared versus independently redrawn midpoint

On a same-offset branch, hold endpoint frames and both path transports
at identity. Allow the midpoint frame at the chosen offset to take the
four values I,i,j,k with equal weights (center frame remains I); this is
a finite local tag-interface control, not a claimed realized October
eligibility distribution or selected Wilson background. Their adjoint
matrices are diagonal sign matrices. For every *same* shared tag the
product Ad(H_b)^(-1)Ad(H_b)=I, so joint normalized noise gives λ² I.
Independently redraw the midpoint for the second edge: each edge marginal
is the zero matrix and their product is 0. The off-diagonal two-tag products
need not be positive entrywise. This falsifies factorization from the
actual connector algebra alone, not a physical Ward sign or RP failure.
No numerical sampling or fitted probabilities.

Replay: `python3 -I -B packet/verify.py`.
