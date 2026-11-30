# Independent review of the complete electric center pairing

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Author reviewed: `/root/current_margin_audit`; disclosed algebraic
contributions by `/root` are retained in the manuscript.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`.

**Decision:** accept the exact source involution, the smaller complete
error matrix, strict positivity of its removed first diagonal entry,
and the stated limitation of pointwise separators. No actual physical
origin exclusion, signed endpoint, determinant margin, normalized
current margin or tuned family follows. The unchanged score is
`1011/25 = 40.44`; new completion credit is zero.

## Independent analytic checks

1. Negating all spatial links on the two original sink slices
   `t-1,t+1` changes exactly the four temporal cuts
   `t-2,t-1,t,t+1`. Each contains `3N^3` plaquettes. All four leaves
   of both complete electric sink clovers reverse, while the full
   probe at zero is unchanged. The adjoint Wilson matrix is exactly
   invariant, including its seam and singular-chart Pfaffian
   polynomials. Thus both entire real response polynomials reverse
   sign. This holds also at odd periods; it uses no physical-space
   restriction.

2. The Wilson weight is not invariant. Pairing its two evaluations
   gives exactly the displayed hyperbolic sine of the full sum of
   affected plaquette traces. This explains why unweighted Haar
   cancellation does not evaluate the signed physical center. A
   nonzero real linear combination with coefficients independent of
   the integration variable takes both signs. The manuscript
   correctly leaves integrated positive separators open.

3. For the two evaluated complete weight errors, the identity
   `2(a^2+b^2)=(a-b)^2+(a+b)^2` applies after averaging over the
   source-preserving Haar change of variables. The source product
   is even. It proves the full matrix subtraction, including its
   off-diagonal entry. The expansion keeps both complete `1,-2,1`
   triples. The two cross-orbit mixed integrals are equal by the
   involution, not zero. There are eighteen scalar families in that
   expansion, nine inherited and nine cross-orbit families.

4. The proof of strictness is valid at each fixed original mass.
   If the full first response polynomial vanished for every gauge
   field, an independent center change on probe slice zero would
   isolate its electric--electric part and force that polynomial
   to vanish. Integrating this implication contradicts the imported
   strict electric selfresponse. This proves nonidentity of the
   pointwise polynomial, not nonvanishing of its signed physical
   integral. The distinction is maintained.

5. At identity links, the even error is strictly larger than
   `(q_(N,J)-N^(-84N^3))/2`. The imported bounds
   `q_(N,J)>N^-276`, `q_(N,J)<N^-128` and pointwise positivity of
   the same finite character kernel justify every sign. The
   unchanged positive term `N^(-96N^3)` supplies strictness in the
   first estimate, and `84*36^3=3919104>276` supplies the second.
   The full gauge manifold is connected. A nonzero real analytic
   source cannot vanish throughout the open set where this error
   is nonzero. Full Haar support therefore proves strict positivity
   of the removed `11` entry. This gives no quantitative lower size
   and does not make the entire removed matrix positive definite.

6. Both electric character boundaries have the stated parities.
   For highest weight `n`, the character derivative changes by
   `(-1)^(n+1)`, and the link derivative of the plaquette trace
   changes sign. Their product therefore has parity `(-1)^n`.
   Taking `n=J+1,J` gives the two different displayed factors.
   Neither boundary disappears because the remaining plaquette
   product also changes. All source contacts and cubic terms are
   retained; no uncorrected finite-character Ward identity is used.

The same-pairing operation is auxiliary to each integral. The two
independently integrated physical histories in the original numerator
and determinant remain independent. The error-vector and error-matrix
divisors remain the actual current and its square; the original joint
two-history error-matrix divisor remains `(Z_N c_2)^4`.

## Frozen replay and independence

I read the full proof, its verifier and the imported reality and
strictness statements, and independently checked the implications
above. I then ran the frozen verifier without its write option:

```text
python3 -I -B analytic/verify_complete_electric_center_pairing.py
passed=true; primary_method_groups=2; source_pins_checked=9
physical_integrals_evaluated=0; physical_origin_exclusion_certified=false
```

The relative command above is executed from this packet directory.
The program checks the complete clover signs for periods 36 and 39,
all adjoint color entries, both full-source matrix identities, all
character parities through their actual cutoffs, and both boundaries.
Its finite-period replay is not a replacement for the arbitrary-period
analytic proof or for the imported strict selfresponse theorem.

The adjacent JSON binds all thirteen author-component files, including
the nine immutable input copies. This review adds zero primary method
groups. The reviewer authored the separate endpoint-reflection note;
that note is outside this independent review and is reviewed by `/root`.
