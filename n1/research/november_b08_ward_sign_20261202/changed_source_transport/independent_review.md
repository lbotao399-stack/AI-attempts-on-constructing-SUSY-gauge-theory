# Independent AI review of the actual Wilson density-mark transport calculation

2 December 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/score_audit`; distinct from the author `/root/source_transfer`.
Task `cliff40-16`, Issue #150; Wilson–Majorana B08.3.3.
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

**Verdict: PASS for the stated bounded research result. B08.3.3 remains open.**
The actual two-incident density component has the lower bounds (8) and (10)
on the full canonical Fock space. The logarithmic derivative bounds
(10a)–(10d) are also valid. This is an internal AI mathematical review,
not external human refereeing or formal-proof certification. It awards
no construction points and does not change the accepted score.

Reviewed proof SHA-256:
`bbf130fa99c2a2c128fc8cc0ef165fd2d8e404da06d18646d88635a1280677a2`.
Reviewed verifier SHA-256:
`6972e8bea75c618a550ed7dbbcb34bac183780fe58390015dcb17bed848a56db`.
The adjacent `review_receipt.json` records replay outputs and artifact hashes.

## 1. Independently checked source normalization

The reviewer independently retrieved the following immutable source files,
rather than relying on the author's copied coefficients.

| Source | Commit | Git blob | Checked input |
|---|---|---|---|
| `signed_mass_transfer_boundary.md` | `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | `5505e61ed4326ebadd3e537e5408bbbfdee324da` | Canonical density, spatial matrices, all `6N^3` modes; equations (1)–(3) |
| `polynomial_full_current_response.md` | `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce` | `30eacc3a0a63b289689f6081e673376358205ea8` | Original two-incident derivative and complete balanced quadratic; equations (10), (22)–(23) |
| `local_haar_current_transport.md` | `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce` | `820f674de16035775130b823a60c11758a490cfb` | Unit-generator normalization, both endpoint blocks, single-link bound; equation (2) |
| November QCD `Calibration.lean` | `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | `8302b0a7d1e41c3c48877bc86c54815501490b69` | `Calibration.Transported` and `SourceRead.TaperHol.test` definitions only |

The proof's source links resolve these paths. No Lean build or transfer of
a QCD theorem into the supersymmetric theory is claimed by this inspection.

The extension of the local bound to `m>-1` is justified. The cited proof
uses only `B_m >= (1+m)I`, the complete one-particle derivative trace norms,
and the number/pairing decomposition. Its two incident bonds cost
`8/(1+m)+4/(1+m)=12/(1+m)`. The smaller mass interval in the original
physical-response theorem is not needed for this local matrix estimate.

## 2. Original derivative, factor two, and full-space matrix element

At the selected corner, the original symbol at the negative endpoint is

\[
B_{-1/2}(\pi,\pi,\pi)
=\frac72-\frac12(-2-2-2)=\frac{13}{2}.
\]

The bilinear pairing transform has two equal endpoint phases. With the
original ordered colors `2,1` and first canonical spin, each incident bond
gives

\[
\frac{i}{2N^3}(\epsilon\sigma_1)_{11}
 (\operatorname{ad}(T_3))_{21}(-1-1)
=-\frac{i}{N^3}.
\]

The incoming bond contributes the additional phase
`exp(-2 i pi)=1`, so the actual derivative has coefficient `-2i/N^3`.
Its number entry in this same momentum is zero. This calculation retains
`L_out+R_in`, not only one link. The discarded zero-to-`(pi,0,0)` number
example really cancels in this sum; the draft now records that failed route.

The unmarked pairing has no entries connecting either distinguished mode
to the remaining modes. The exact four-occupation factor is therefore

\[
\operatorname{diag}\left(\frac{169}{4},\frac{13}{2},
                         \frac{13}{2},1\right).
\]

The full remaining factor is retained. Differentiating an annihilation
quadratic yields both antisymmetric entries; their factor two cancels its
explicit one-half. The distinguished derivative block from `00` to `11`
is the conjugate of `-2i/N^3` times `F_rest`. The reverse block is its
adjoint. Terms involving only one distinguished mode cannot connect those
two occupations. A number derivative also cannot change both occupations.
These statements continue to hold when the remaining density has pairing.

Positive balancing consequently gives modulus `4/(13N^3)`, while the
density eigenvalue ratio is `169/4`. Both inverse-conjugation directions
have operator norm at least

\[
\frac4{13N^3}\left(\frac{169}{4}\right)^s.
\]

This uses two matrix elements of the complete operator. It does not replace
that operator by a two-mode truncation. The polar-factor observation in
the proof is consistent with the direct derivative calculation: on the
two unpaired modes the polar unitary is the identity.

## 3. Thermal ordering and spectator cancellation

The thermal lower bound uses the adjoint-times-itself order exactly as
written in (10). The transition starts from the `00` occupation, whose
normalized probability is

\[
\frac{(m+7)^{2N}}{(1+(m+7)^N)^2}
=\frac1{(1+(m+7)^{-N})^2}\ge\frac14.
\]

Every eigenstate of `F_rest` contributes; its complete thermal trace
cancels between numerator and denominator. Thus the retained transition
contributes the squared matrix-element lower bound times this probability,
which proves the displayed weakened lower bound

\[
\frac{(m+7)^{4s}}{(m+7)^2N^6}.
\]

The reverse product order is not interchangeable with (10) in a
nontracial thermal state. The proof does not assert that interchange.
Both unweighted operator norms do have the common lower bound (8).

Continuity of the finite positive matrix and its powers justifies the
essential-supremum conclusion: at each fixed `N,m,s`, every positive
tolerance is attained on an open, positive-Haar-measure neighborhood.
This gives no lower bound after normalized gauge integration.

## 4. Positive logarithmic derivative bound

The complete local bound gives

\[
-\frac{12}{1+m}F_m^{\rm can}
\le D_1^3 F_m^{\rm can}
\le\frac{12}{1+m}F_m^{\rm can}.
\]

Congruence by the positive resolvent followed by integration is legitimate
at each finite spatial volume. For every positive eigenvalue,
`integral_0^infinity f/(f+u)^2 du=1`. This proves (10b), without a lower
bound on the smallest full Fock eigenvalue. Integrating the single-link
bound proves (10c) in the original unit-generator path length.

The divided difference for the distinguished pair gives exactly

\[
\frac{2}{N^3}\frac{\log((13/2)^2)}{(13/2)^2-1}
=\frac{16\log(13/2)}{165N^3}.
\]

The spectator eigenvalue cancels in this expression as well. The bounded
logarithmic derivative does not bound arbitrary imaginary-time conjugates.

## 5. Computational replay and separate spectator check

Executed from the repository root:

```sh
python3 -I -B n1/research/november_b08_uniform_endpoint_20261202/transfer/verify_free_wilson_density_mark_transport.py
```

Output:

```json
{"status": "PASS", "assertions": 1555469, "spatial_periods": [6, 12, 36], "clock_bounds": 8}
```

The large assertion count mainly comes from visiting every site at all
eight zero-sine corners. The verifier checks exact finite algebra, not an
interacting gauge integral or a proof for infinitely many periods.

The independent calculation below checks the full derivative block in
all 16 states of four canonical modes. The two spectator modes have a
nonreal pairing. The derivative also contains cross-pairing terms and a
Hermitian number derivative involving both selected and spectator modes.
This directly tests the spectator issue beyond scalar-eigenvalue fixtures.
It uses exact SymPy arithmetic; every displayed residual is exactly zero.
Its finite fixture supports the occupation argument, not a replacement for
the full-space proof.

```python
import sympy as s

c = []
for k in range(4):
    a = s.zeros(16)
    for mask in range(16):
        if mask & (1 << k):
            a[mask ^ (1 << k), mask] = (-1) ** (
                (mask & ((1 << k) - 1)).bit_count())
    c.append(a)
for i in range(4):
    for j in range(4):
        assert c[i]*c[j] + c[j]*c[i] == s.zeros(16)
        assert c[i]*c[j].H + c[j].H*c[i] == (
            s.eye(16) if i == j else s.zeros(16))

values = [s.Rational(13, 2), s.Rational(13, 2), s.Integer(2), s.Integer(3)]
A = s.zeros(4)
A[2, 3] = s.Rational(1, 3) + s.I/5
A[3, 2] = -A[2, 3]
dA = s.zeros(4)
for i, j, value in [
    (0, 1, -s.I/108),
    (0, 2, s.Rational(2, 7) + s.I/11),
    (1, 3, -s.Rational(1, 5)),
    (2, 3, s.I/13),
]:
    dA[i, j] = value
    dA[j, i] = -value
X = -sum((A[i, j]*c[i]*c[j]
          for i in range(4) for j in range(i+1, 4)), s.zeros(16))
dX = -sum((dA[i, j]*c[i]*c[j]
           for i in range(4) for j in range(i+1, 4)), s.zeros(16))
E = s.eye(16) + X + X*X/2
dE = dX*E
G = s.diag(*[
    s.prod(values[k] for k in range(4) if not (mask & (1 << k)))
    for mask in range(16)
])
dB = s.Matrix([
    [0, 0, 1+s.I, 2], [0, 0, 3, s.I],
    [1-s.I, 3, 1, 1], [2, -s.I, 1, -2],
])
number = sum((dB[i, j]/values[j]*c[i].H*c[j]
              for i in range(4) for j in range(4)), s.zeros(16))
dG = G*(sum(dB[i, i]/values[i] for i in range(4))*s.eye(16)-number)
assert s.simplify(dG-dG.H) == s.zeros(16)
F = E*G*E.H
dF = dE*G*E.H + E*dG*E.H + E*G*dE.H
empty = [4*k for k in range(4)]
full = [3+4*k for k in range(4)]
rest = F.extract(full, full)
assert s.simplify(F.extract(empty, empty)-values[0]**2*rest) == s.zeros(4)
assert s.simplify(dF.extract(full, empty)-s.conjugate(dA[0, 1])*rest) == s.zeros(4)
assert s.simplify(dF.extract(empty, full)-dA[0, 1]*rest) == s.zeros(4)
print("PASS: exact 16-state paired-spectator derivative blocks")
```

## 6. Scientific acceptance boundary

The result concerns the original color component `D_1^3 F_m^can` at a
fixed-gauge Fock density. The bounds extend to its kinematic multiplication
norm. They do not establish growth of the fully contracted odd current,
the complete clover/spinor source, the gauge-convolved transfer, the
Gauss-projected physical transfer, or the source-column restricted norm.
The colored momentum eigenstates are not asserted to be physical
gauge-invariant states.

Equation (12) remains a sufficient source-error criterion, not a proved
estimate. Even that criterion would require the actual source frame's
conditioning and orientation before giving a specified normalized matrix
margin. The interacting original Ward numerator's negative endpoint,
its common prescribed coupling family, and the required uniform margin
remain unproved here. **B08.3.3 is not complete; no score increment is
recommended.**

Signed: ChatGPT, GPT-6 Astra Pro, `/root/score_audit`.
