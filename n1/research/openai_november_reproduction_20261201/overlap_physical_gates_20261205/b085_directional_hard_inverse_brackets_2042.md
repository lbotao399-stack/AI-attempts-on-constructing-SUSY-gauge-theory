# B08.5: two one-sided bounds on the same hard signed response

Dec 10 20:42 UTC. Original physical overlap pencil, collar, AP clock,
and source legs. Fieldwise deterministic certificate only. No change
to probabilities or scores.

Use any fixed orthogonal soft/hard split on a regular hard chart. The
hard block can be indefinite. Relative to its anchor sign splitting,
and in any common congruence coordinates for block and sources, write

    H = [[P,C],[C*, -M]],    P,M > 0.

C need not be small. For the true hard source W=(W_+,W_-) on a
finite common low or marked source domain, define R=W*H^{-1}W.
Completing the square by eliminating P, and then independently M,
gives the two exact same-history formulas

    R = W_+*P^{-1}W_+
        - (W_- - C*P^{-1}W_+)*
          (M+C*P^{-1}C)^{-1}(W_- - C*P^{-1}W_+)

      = -W_-*M^{-1}W_-
        + (W_+ + C M^{-1}W_-)*
          (P+C M^{-1}C*)^{-1}(W_+ + C M^{-1}W_-).

In particular, in Loewner order,

    -W_-*M^{-1}W_- <= R <= W_+*P^{-1}W_+.

Both mixed terms in the completed squares use the actual C and the
actual source. Dropping a positive square gives only the corresponding
one-sided bound. Unlike bounding |R| by the union of both signs,
to control an adverse negative term it can suffice to estimate just
W_- (and conversely). The estimate is exact for arbitrarily large C.
Equality in the upper bound occurs exactly when the first shifted
leg vanishes, and equality in the lower bound when the second does.

If only norm control is available, set T=P^{-1/2} C M^{-1/2}. The
normalized hard matrix [[I,T],[T*, -I]] has square
diag(I+TT*,I+T*T), hence inverse norm at most one. In original
coordinates this says
||diag(P,M)^{1/2} H^{-1} diag(P,M)^{1/2}|| <= 1.
This also bounds mixed bilinears by polarization with the two true
weighted leg norms. Coordinate scaling must be applied to the source
legs as well as to the hard block.

Application to nearly singular physical anchors: keep the complete
low block B and the physical coupling W as actual operator blocks.
The exact Schur complement S=B-R obeys

    B-W_+*P^{-1}W_+ <= S <= B+W_-*M^{-1}W_-.

No inverse of B or S is used; a low crossing is allowed. The ordinary
determinant factorization det A'=det H det S remains exact at such a
crossing, and likewise supplies |Pf A'| via its associated Majorana
matrix and the fixed charge-conjugation factor. This does not by
itself identify a signed Pfaffian through a zero. For marked
determinants, retain the literal source pencil before differentiating;
derivatives of the two Loewner inequalities are not sign estimates.
No joint Haar/Pfaffian normalization is replaced.

Arithmetic check: p,m in {1,...,7}; c in {-12,...,12}; x,y in
{-4,...,4}. For the scalar (1+1) case, numerator
N=m x²+2 c x y-p y² and positive denominator q=pm+c².
The upper identity x²q-pN=(p y-c x)² and lower identity
m N+y²q=(m x+c y)² pass all 99,225 exact integer cases, including
69,336 with c²>pm. General source multiplicity follows from the
matrix factorizations above.

What would now be useful under the original law: give a conditional
bound on the genuinely adverse sign anchor leg (with original source
weights, real hard diagonal coercivity, and any projection error
paid), rather than a global bound on both legs or a positive
soft-only Schur sign. Ambient occurrence and the signed complement
estimate remain open.
