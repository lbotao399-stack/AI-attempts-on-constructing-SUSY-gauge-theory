# Separate review and exact replay of the theta/source verifier

27 November 2026, America/Los_Angeles.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root. Human operator: Li Botao.
Program author: /root/theta_lattice.

**Decision: accept the stated finite algebraic checks.**
This is a distinct internal AI code review and read-only replay.
It is not a proof of arbitrary-volume estimates or an external review.

I read the entire verifier before running it. Its frozen inputs are:

| File | SHA256 |
|---|---|
| theta/integer_theta_extension.md | d5388e93a18d8e1332f7d6728238b0ed0ed6c170ca68638077bc847d0898b4de |
| theta/verify_integer_theta_extension.py | f735fb158a3b3b8b236a930b063b60b08770213830d4de97936ca688c53960a6 |
| theta/integer_theta_certificate.json | 9f3c58378903cde3df94c5af30a07bbb881dc865cd084df264d47ef34c93590c |

The exact command actually executed was

    python -I -B b08-next40p35/theta/verify_integer_theta_extension.py

It exited zero and reproduced the frozen certificate:

    passed: true
    declared_checks: 52
    complete_even_source_coefficients: 2048
    clover_charge: -9/(128*pi^2)
    mode: read-only replay

The proof, program, certificate and three other frozen component proofs
had unchanged hashes after the replay. No authoring flag was passed.

## What the code checks

All arithmetic in the matrix, source and clover calculations is exact
rational or Gaussian rational arithmetic. Hermitian inertia is computed
by complete one-row or two-row congruence pivots. Both signs of each
two-row block are counted, and null rows are counted explicitly.
This is a finite exact algorithm; it is not a restriction of a
physical field space.

The Clifford fixture uses all four spinor positions and the declared
Majorana pairing. It checks the factor i in the physical parity lift
and explicitly detects the wrong pairing if that factor is dropped.
For every one of the sixteen boundary-sign probes, it uses all eight
fundamental rows, noncommuting rational SU(2) links, complete gauge
conjugation and parity. A flat center twist is checked against its
permutation of the entire list of probe matrices.

The physical one-cell fixture has all twelve adjoint Majorana rows
and the original antiperiodic temporal sign. The complementary-Pfaffian
recursion enumerates all2048 even source subsets with their full
ordering sign. The canonical Pf(C) is minus one in this spin-first
ordering, and the code retains that sign. Its source-parity check
compares every coefficient, rather than only a vacuum determinant.

The separate complex-mass fixture has

\[
 m=-\frac1{10}+\frac i7,\qquad u=\frac1{10},\qquad
 r=\frac15,\qquad 2u+r=\frac25 .
\]

It is explicitly nonnormal. Exact inertia checks the full positive
Gram comparison used in the response theorem. Every one of its2048
complementary source coefficients is tested against the shifted-vacuum
inequality by comparing rational fourth powers. This finite check does
not use numerical singular values or a physical inverse.
Its mass is an algebraic test of that matrix lemma, not an assertion
that this fixture satisfies the N-at-least36 partition theorem.

The thermal zero-mode fixture is also a complete one-cell Wilson
operator: temporal fundamental link i sigma3, spatial links identity.
It has rank four, zero vacuum coefficient, and nonzero degree-eight
and degree-twelve saturated coefficients. The source polynomial remains
complete. This checks the distinction between vacuum vanishing and
source saturation.

The final gauge fixture retains all64 links on the2^4 lattice.
Each link is a specified rational unit quaternion. The code evaluates
all four leaves of all six curvature planes at all16 sites.
The epsilon contraction has the exact factor

\[
 -\frac1{4\pi^2}\operatorname{tr}
       (F_{01}F_{23}-F_{02}F_{13}+F_{03}F_{12}),
\]

which equals the all-index expression in the theorem. Its complete
sum is -9/(128 pi squared). The proof of nonintegrality uses pi
greater than three, rather than a rounded decimal charge.

## What these checks do not establish

The one-cell fundamental indices in the supplied compact fixture all
happen to be zero; the certificate says so. The separate full eight-row
Hermitian inertia example checks a nonzero diagnostic index, but it
is not advertised as a nonzero-charge Wilson gauge configuration.
The arbitrary-lattice charge and classical matching statements belong
to their analytic proof and its distinct review.

Likewise52 is the number of declared grouped checks. The2048 source
positions are the exhaustive contents of two of those checks; they
are not added to52 to inflate a test total. No interacting Haar
integral, physical critical mass, rough-link locality, continuum
universality, anomaly restoration or score increment is computed.

The new all-source inequality has its separate analytic review in
response/reviews/full_source_theta_review.md. I reviewed that theorem
but did not author it or this verifier. I requested the focused
source-minor checks during this turn; that contribution is disclosed.
