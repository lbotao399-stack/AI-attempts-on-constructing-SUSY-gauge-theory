# Separate implementation review and read-only replay of the interface checks

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Program and finite-certificate author: the distinct agent `/root/theta_lattice`.
Scientific input: `9b4dac37de58729ce0734963ab47e287e1cfee33`.

**Decision: accept the implementation and exact replay at their declared
finite scope.** This is an attributed internal AI review, not external human
refereeing or a formal proof checker. The reviewer coordinated the work and
discussed analytic constants with the authors; the review is not blind.

I read the complete 295-line program, the author's finite-check explanation
and receipt. I then executed, without its certificate-writing option:

```sh
python -I -B b08-next40p32/interface/verify_full_link_theta_variation.py
```

The process exited zero and returned exactly:

```json
{"passed": true, "declared_checks": 13, "complete_even_source_positions": 2048, "mode": "read-only replay"}
```

The program reconstructs its results before comparing them to the frozen
certificate. Its standard path writes no file. The input certificate is not
used to select an expected matrix entry or construct an answer.

## Implementation examined

The Clifford matrices and original Majorana pairing are checked as complete
four-spinor matrices. Every rational link is a full SU(2) matrix. The program
checks all three color directions and all four link directions in both the
fundamental and physical adjoint representations. It forms both Wilson hops
with the stated signs and verifies their nonconstant frequency ranks.

All sixteen eight-row diagnostic determinants are calculated independently
as Laurent polynomials, not inferred from a chosen eigenvalue. The physical
twelve-row skew matrix has its temporal antiperiodic sign and the stated
complex test mass. The recursive Pfaffian uses the complete original row
order and visits every even source mask. Its multiplication by a power of
the Laurent variable is undone by the exact complementary-row count. The
full vacuum Pfaffian is separately squared and compared to the determinant.
Source-order signs cannot change frequency supports, which is the claim
tested here. All 2048 positions, including the 236 zero polynomials and the
saturated coefficient one, are retained. The 2048 positions belong to one
grouped assertion and are not added to the total of thirteen checks.

The multiple-crossing example uses complete eight-row matrices. Its two
circle zeros each have determinant multiplicity four and charge jump four.
The assigned-zero spike has the same charge on both open sides, so its
essential variation is zero even though its pointwise variation is eight.
The identically singular example is handled separately. These are explicitly
algebraic stress fixtures, not claimed Wilson gauge configurations. The
circle test includes both the seam and interior jump, and verifies the
original sign and the factor of four pi by an exact trigonometric identity.

The quartic and octic evaluation kernels are integrated against every
monomial of their declared degrees. Their squared norms are compared with
their values at zero. The octic triangle bound is an exact rational sum.
The disclosed earlier author failure was an unevaluated symbolic identity;
the final explicit complex expansion proves the same intended equality.

## What this replay establishes

The thirteen declared finite checks and the frozen certificate are
reproducible. They supply complete-matrix and exact polynomial stress
checks for the analytic arguments. They do not prove the arbitrary-volume
crossing theorem, a compact interacting integral, normalized Ward bounds,
critical-mass location, continuum theta matching or any score increment.
Those conclusions require their own separately attributed analytic and
scope reviews. The companion proofs retain those boundaries.

The machine-readable snapshot pins the exact program, proof, certificate,
author explanation and this review. No scientific or canonical file was
changed by the replay.
