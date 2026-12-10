# Independent supplementary review — projected finite shift, final R132 §4

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only.
Human operator Renko6626. Independent native Dot Astra AI reviewer
(not a human referee or another model-family signoff). Supplement to
`soft_coherent_shift_review132.md`, which reviewed the earlier
author derivation before §4. Final author note
`soft_coherent_shift132.md` **71fafcafa0c4f2c379ba549f4ad796552355ec0f**,
R131 raw input 7fd7faa32a628a5b95cb378f9ede2b83860b1867, frozen
criterion 496b64b7c802cf87e13431a8b22630ea45a352a2.
**Accept §4 within its explicit B-internal-reference and physical
survival hypotheses.** No physical response lower, D06 closure, G,
score or route change.

1. Raw B-only map: the designated complete perpendicular reference
loops now live *inside B* and in the frozen non-μ coordinates there.
The denominator in the normalized array sums over those same
deterministic B links; neither C nor any other exterior enters.
It is allowed to freeze more than those reference coordinates when
using the conditional Haar proof of §1. The resulting map remains
a deterministic bijective function of B at fixed mass, because all
its reference links stay fixed. For every local center sign cochain,
the reference adjoints and hence entire array are unchanged; center
signs commute with the SU(2) exponentials. In particular the map
commutes with restriction of the global-flat center group used in
R131. With fhat chosen as a measurable function of Z_B=(X_B,w_B,m),
it is invariant under that group; changes of conditional-expectation
version on null sets remain null on composition by T_t because its
pushforward has absolutely continuous density Λ_−t. Thus Q_t=
fhat∘T_t is a B-measurable global-flat invariant function.

2. Apply the exact full syndrome quotient
(X_B,w_B,χ_B) of R131 soft_strip_quotient131.md
ee6192af574ff36153a6149be9fdf55751875626 and
soft_stratified131.md 8bc1b281ea2124c2008916a222205a0f822f16e2.
On the *old* good event G_B, χ_B=all plus, so Q_t is a measurable
function of Z_B there. A shifted field need **not** stay good.
No claim that Z_B∘T_t is globally determined by Z_B is warranted.
The intended qhat_t=P_ZB Q_t is the literal same-law prediction,
not a selected reference lift or deterministic reduced shift.

3. For h=f−fhat, the same inverse likelihood and interpolation as
the already reviewed §3, per mass, give
 ||h∘T||²≤C E_B^(1−θ)(C p B')^θ.
The author's replacement uses the explicit uniform upper bound
E_B≤C poly(beta) D N^-3.8653125 *before* extracting the factor
E_B^-θ: monotonicity at 1−θ>0 and θ=1/(q−2)=O(1/beta)
recover precisely the stated power, up to poly(beta), since
log N=beta/4. There is no assumption on a lower actual E_B.
Integrating first the per-mass interpolation Hölder inequality
uses only the linear mass average of B'_m, as in §3. For
p1=floor(p/2)>2, p=q=ceil(beta)+8, the actual moment
 ||Q_t||_(p1,m)^2 ≤ ||Λ_−t||_(q,m)^(2/p1)
   ||fhat||_(p1 q/(q−1),m)^2
is justified by exact change of variables; p1 q/(q−1)≤p and
conditional contraction gives ≤C p B'_m. Again no arbitrary-point
bound on a Borel representative is used.

4. The factor 5 in (7) is the conditional variance decomposition
in R131 soft_stratified131 §3. For any Q in L^p1 already Z-measurable
on G, write a=P(G|Z), u=E[Q|Z,G], v=E[Q|Z,G^c]. Its unconditional
projection error is E[(1−a)Var(Q|Z,G^c)] +
E[a(1−a)|u−v|²]. Bound the first term by
||Q||_p1² P(G^c)^(1−2/p1); split the second into 2 times each
of the u and v terms, applying Hölder with subprobability a dμ
for u and conditional Jensen on G^c for v (as in pinned R131).
No inverse rare denominator. The old bad event bound is uniformly
C D N^-3.8653125 per mass, and p1 proportional to beta so the power
correction at the explicit bound is at most a constant. Linear
mass average suffices. Since Q_t is invariant as above, it
satisfies exactly the good-fiber premise; no postshift gate
probability has been charged.

5. Actual displacement minus projected reduced displacement equals
(h∘T−h)+(Q_t−P_ZB Q_t); its L² norm is bounded by the three paid
norms in (6),(7) and the original local projection norm. Therefore
the difference of the square roots of the two response energies
is O(sqrt(poly(beta) D N^-3.8653125)). On e_j≥cW², with
O(1/(WH)) true raw layers and D≤H, the sum of squared differences
of their square roots divided by sqrt(e_j) is at most
poly(beta) W^-3 N^-3.8653125≤poly(beta) N^-0.8653125=o(1).
For an individual layer squared relative difference is
o(W), because W≥c/N and D=poly(beta). If normalizing by
||fhat||² instead of e, use ||fhat||²=e−||h||²≥e/2 and
(5), which bounds every raw normalized displacement by O(1).
This adds at most the same order. The claimed lower W^(1−η)
and most-layer upper stability on survival follow from these
norm estimates and the previously verified raw loss criterion.
An optional total-squared-response comparison also follows:
(5) and concavity give Σ_j D_j/e_j ≤
C (#layers)^θ (Σ_j ell_j/e_j)^(1−θ)=O(log(1/W)),
since #layers≤C N and θ=O(1/beta), so its square-root-vector
error yields o(1) in the total as well. No reduced Markov
assumption or new physical response lower.

Independent finite regression
`verify_soft_coherent_quotient_review132.py` verifies 3 immutable
source inputs (including final author SHA) and 100 exact positive
finite center-orbit fixtures with a B-only bijection, deliberately
nontrivial postshift bad events and no global deterministic reduced
shift. It checks the inverse likelihood, transported L² and
L^p1 moment arithmetic, old-gate conditional variance and
projected-response norm triangle. Executed
`python3 -I -B verify_soft_coherent_quotient_review132.py` exit 0.
These finite fixtures isolate the measure-theoretic step, not a
claim that a toy orbit law equals the native Wilson law. The gauge
and complete-face geometry review and analytic estimates above
are the basis for the native scope. No end-to-end Lean proof
or scientific grade change.
