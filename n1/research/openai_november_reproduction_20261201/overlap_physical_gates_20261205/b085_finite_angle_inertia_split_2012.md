# B08.5: finite-angle sign decomposition for the full Pfaffian ratio

Dec 10 20:12 UTC. Same admissible links, physical overlap mass convention,
collar and AP spin structure. Draft research check only. This is a
fieldwise identity for the complete native ratio, not a probability bound.

Fix a regular original anchor A, the Hermitian overlap matrix at chosen
physical mass, and let A'=A+E be the actual overlap matrix after the
physical edit. Write D=|A|, J=sgn(A) and K=D^{-1/2} E D^{-1/2}. Use the
fixed positive/negative splitting of J (a sign split, not an energy
cut). Set

    P = I + K_{++},   M = I - K_{--},   C = K_{+-}.

Suppose P,M are positive definite. No smallness assumption on C is
required. The full congruence is

    D^{-1/2} A' D^{-1/2} = [[P,C],[C*, -M]].

By Schur elimination this is congruent to diag(P,-M-C*P^{-1}C).
It has unchanged inertia, including for every point of the affine
matrix interpolation from A to A'. Let T=P^{-1/2} C M^{-1/2}.
The full regulator-free absolute determinant ratio is

    log |det A'/det A| = log det P + log det M + log det(I+T*T).

For the absolute Majorana Pfaffian the right-hand side is divided by 2:
Pf(B)^2=det B and the fixed charge-conjugation factor relating B to A
cancels. Along an actual continuous regular link path with the same
diagonal positivity one may also continue the absolute sign from the
anchor; the affine *matrix* interpolation alone is not a physical link
interpolation or a sign claim across other charts.

The mixed-sign contribution is nonnegative and exactly bounded by

    tr(T*T)/(1+||T||²) <= log det(I+T*T) <= tr(T*T).

The sharper lower bound (log(1+||T||²)/||T||²) tr(T*T) follows by
concavity, with the value 1 at zero. For spectral intervals
p_min I <= P <= p_max I and m_min I <= M <= m_max I, the mixed norm
satisfies

    ||C||_HS²/(p_max m_max) <= tr(T*T) <= ||C||_HS²/(p_min m_min).

Thus a deterministic lower certificate can pair the true two diagonal
minors with a same-field estimate of the mixed weight, even when the
usual small-global-K trace expansion fails. For an upper bound the
same decomposition retains the positive mixed term instead of
artificially dropping it. To quadratic order along a linear perturbation
near K=0, the bracket is tr(K++)-tr(K--)
- (||K++||_HS²+||K--||_HS²)/2 + ||C||_HS². For an actual link
two-jet also use the linear trace of the second coordinate derivative,
as in b085_gauge_horizontal_two_jet_1942.md.

Pure periodic gauge edits with original transported marks still have
zero total ratio. They can have nonzero mixed contribution, which then
cancels against the diagonal sum. The certificate acts only on the
*full* combination. For a genuine source insertion differentiate the
full factorization with the true mark retained when positivity persists;
do not infer a marked expectation from the unmarked fieldwise sign.

Algebra check in integer arithmetic: four positive 2x2 anchor blocks
(I, [3 1;1 2], [5 -2;-2 3], [9 4;4 2]) for P and M; all choices of
entries of C from {-6,-1,0,2,8}. For all 10,000 cases the sign-adjusted
block determinant times det(P) equals det(det(P) M+C* adj(P) C),
and is at least det(P)det(M) before multiplication. In 4,084 cases
the ratio to det(P)det(M) exceeds 100, illustrating why a small C
assumption is unnecessary. These are exact algebra checks, not
production overlap tests.

Remaining input: conditional comparison of the weighted diagonal and
mixed terms for a genuine nongauge edit under the original pressure,
including possible near-zero anchors and the signed sources. Neither
a native threshold nor a graded/complete-only score changes.
