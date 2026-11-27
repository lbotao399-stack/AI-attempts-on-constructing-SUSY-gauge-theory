# Exact finite checks of the one-link interface calculation

27 November 2026, America/Los_Angeles. Author: ChatGPT, GPT-6 Astra Pro,
`/root/theta_lattice`. Human operator: Li Botao. Actual source input:
`9b4dac37de58729ce0734963ab47e287e1cfee33`.

The command actually executed was

```sh
python -I -B b08-next40p32/interface/verify_full_link_theta_variation.py --write
```

It exited zero with **13 declared grouped exact checks** and wrote
[the certificate](full_link_theta_variation_certificate.json).
[The author receipt](author_receipt.json) pins the program, proof,
certificate and source registry. Python is 3.12.14 and SymPy is 1.14.0.
A separate reviewer can run the same command without `--write`; that mode
compares the exact result with the frozen certificate and writes nothing.

The complete one-cell Wilson fixture has four rational noncommuting
SU(2) links. For every one of the three original color generators and
four hopping directions, the verifier constructs the entire fundamental
and physical adjoint matrices and checks both nonconstant frequency
coefficient ranks. Each full fundamental probe retains eight rows;
the physical Wilson Majorana matrix retains twelve rows, its thermal
temporal sign and its original charge-conjugation pairing. Its test mass
is exactly `-1/10 + i/7`; this is a matrix-polynomial test mass and does
not assert membership in the physical N-at-least-36 analytic tube.

Every one of the sixteen boundary-sign probe determinants is calculated
as an exact Laurent polynomial. All sixteen attain all nine exponents
from minus four through four. The physical vacuum Pfaffian attains
exponents minus four, minus two, zero, two and four; its square is checked
against the determinant of the complete twelve-row skew matrix.

The program computes all **2048** even complementary Pfaffians of the
complete physical source polynomial, including the empty and fully
saturated source positions. The fixed source-order signs and Majorana
normalization do not change their frequency supports. The degree bound
concerns these Gaussian Majorana source coefficients before additional
gauge-dependent insertions. A clover factor or other smooth gauge factor
is retained separately and need not have degree four. Their exact
frequency-degree counts are:

| Maximum absolute exponent | Number of source positions |
|---|---:|
| Zero | 293 |
| Two | 852 |
| Four | 667 |
| Identically zero polynomial, retained | 236 |
| Total | 2048 |

These 2048 positions are the contents of one grouped check; they are
not added to the declared check total. Degree four is realized in the
complete finite Wilson fixture. No claim is made that a physical
N-at-least-36 charge orbit saturates the variation constant 128.

Separate complete eight-row Hermitian fixtures check a simultaneous
four-eigenvalue crossing at each of two circle points, with determinant
polynomial `(z^2-1)^4/16` after multiplication by `z^4`. Both circle
zeros have multiplicity four; the two one-sided diagnostics are minus
two and plus two, giving essential variation eight. A second fixture
has a double determinant zero and an assigned-zero point spike but no
essential jump. A third is identically singular and has the prescribed
diagnostic zero everywhere. These are algebraic stress fixtures, not
Wilson gauge configurations. The circle pairing includes both its seam
and interior crossing, and checks the original signed factor `1/(4 pi)`.

The weighted-source companion's complete quartic and octic evaluation
kernels are also checked by exact integration against every monomial
of their declared degree. Their squared norms equal their values at
zero, respectively `225/128` and `99225/32768`; the exact octic Legendre
triangle constant is `1995/256 < 8`. These checks verify the specified
polynomial identities and extremizers; the companion proof supplies
the analytic evaluation and weighted-density inequalities.

The first author attempt stopped because SymPy left an exact
exponential-minus-sine expression unevaluated. Explicit real/imaginary
expansion proved the same symbolic equality; no expected mathematical
value changed. That failed attempt wrote no certificate.

The proof of arbitrary finite-volume variation is in
[the analytic note](full_link_theta_variation.md), independently of
these fixtures. The program computes no interacting Haar integral,
normalized Ward functional, physical critical mass, continuum limit,
anomaly identity or score increment. It is not formal proof verification
or an external human review.
