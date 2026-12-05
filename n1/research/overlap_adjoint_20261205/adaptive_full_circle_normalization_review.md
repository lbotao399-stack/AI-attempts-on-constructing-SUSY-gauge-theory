# Internal AI review of the complete adaptive circle normalization

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`.
Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro,
`/root/overlap_audit`, separately tasked from author `/root/source_integrability`.
Scientific input: main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.
This is an internal AI analytic and scope review, not human refereeing or
formal verification. The reviewer supplied the inverse-source cross-check,
explicit partition brackets, contact wording correction and odd-cell
orientation correction below; those development contributions are disclosed.

## Exact reviewed bytes

| File | SHA-256 |
|---|---|
| [Proof](adaptive_full_circle_normalization.md) | `9fb84998bfa656a340dc848a3f40bac06cf683741a4be2926c05e20e5714ac69` |
| [Checker](check_adaptive_full_circle.py) | `f74fec3ee41c59c9a096793b9189810723a89d46c8cf847c5c5f27d4cc42b7e4` |
| [Imported complete fixture](check_local_mass_spurion.py) | `02541babe8f1aa5184fe1d384d0dbe8db58567c26a9f90b036174bd044be2d20` |

## Analytic decision

Accepted at the stated exact, complete-row scope, conditional only on the
explicitly linked adaptive lift and original terminal representation.

1. Congruence of `Re S=S*(1+FF*)S` by the positive square root gives (2).
   The resulting square matrix satisfies the original overlap circle:
   its `1-2(...)` is unitary, so normality and operator norm at most one
   follow. Reality, chirality and charge compatibility pass through the
   positive square root because the original row map is real and spin
   trivial. This is an invertible change on the entire row space.
2. The two kernel maps in (3) compose to the identity using `Dv=0`,
   `SFv=0`, and the original adaptive kernel identity. They intertwine
   chirality and preserve each chiral nullity. Their norm constants are
   exactly `(7/15)/28=1/60` and `(8/7)/(1+8/7)=8/15`.
3. Equation (5) follows from `R_0F=sqrt(t_b)Q_B`, including the additional
   rows. The row metric is confined to original intermediate cells; its
   square root does not enlarge support beyond those cells. The physical
   terminal transports and thermal signs remain the original ones.
4. In (6), the Berezin Jacobian is the inverse determinant of the positive
   square root. The physical mean has squared coefficient `(b+1)/(2B)`,
   the remaining noise is `(B-b)/(2B)`, and therefore the centered
   parameter and inverse-Dirac scalar contact are respectively
   `(b+1)/(B+1)` and `(B+1)/(2B)`. The latter is the Hermitian part of
   the terminal inverse Dirac matrix; the full Majorana covariance also
   contains the original charge form and its sign.
5. The inverse-source identity on invertible fields is an additional
   consistency check: after the normalized coisometry its skew factor
   equals `[2/(b+1)]Q_B(D^{-1}-1)Q_B*`; multiplying by the new centered
   parameter gives exactly `[2/(B+1)]Q_B(D^{-1}-1)Q_B*`. Thus this
   coordinate change does not itself improve a physical inverse moment.
   The undivided polynomial (6), rather than this inverse calculation,
   supplies the singular-field statement.
6. The auxiliary orientation `Pf(C_y)` is essential. In the physical even
   thermal family the original intermediate charge orientation is one,
   so `Pf(C_z)=Pf(C_y)` gives (8). In the one-terminal-cell checker
   `Pf(C_terminal)=-1`; the original normalized Gaussian kernel must
   explicitly carry its inverse. The corrected checker uses raw row
   Pfaffians divided by `Pf(C_y)` in both reconstructions, checks their
   signed constant coefficient, and integrates the entire terminal
   polynomial back to the original fine vacuum. The signs are checked
   separately with and without auxiliary rows and at a singular vacuum.
7. For (9), the nested physical paths factor at each final cell root.
   The normalized row overlap is exactly `(a/b)^2` times the parent-to-cell
   transport. Disjoint final cells have zero mixed row metric. The
   ordinary Schur determinant then cancels each full spin-color transport
   against its adjoint, leaving the displayed twelfth power. The bounds
   in (10) use `sum_A a^4=b^4` and `1/(7a^2+1)<=1/8`. The brackets for
   the three indicated partitions are exactly `15/8`, `319/256`, and
   `3229/2592`. Independence from links holds within a fixed partition;
   no global differentiability across partition changes is claimed.
8. The locality constant in (11) is exactly
   `56*(8/7)*(15/7)=960/7`. It is an off-diagonal block bound grouped by
   original intermediate cells, using the already established adaptive
   inverse estimate. The global normalized matrix norm remains at most
   one. A circle identity and this locality estimate do not identify the
   matrix with an overlap of a new Wilson stencil.

## Independent finite replay

The reviewer ran, with Python `3.12.16` and SymPy `1.14.0`:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_adaptive_full_circle.py
```

The command exited with status zero and reported:

| Executed controls | Count |
|---|---:|
| Complete matrix, circle, charge and source identities | 53 |
| Noncommuting row-metric fixture checks | 4 |
| Complete singular-kernel checks | 7 |
| Explicit auxiliary and terminal orientation checks | 12 |
| Complete physical-source coefficient comparisons | 16,384 |
| Nested partition scalar checks | 16 |
| Full spin-color transport blocks | 564 |
| Exact constant checks | 4 |

The complete fine matrices have 24 coordinates and terminal polynomials
have 12 coordinates: four spin and three adjoint-color coordinates per
cell. Every terminal subset is compared with direct integration of the
original full fine Gaussian, for two representations and both regular
and singular fixtures. The singular full matrix has 12 exact zero modes.
The nonscalar metric deliberately fails to commute with the full kernel.
Its rational parameter `b=41/9` is explicitly an algebra fixture, not a
geometric ternary blocking claim. The separate no-auxiliary fixture uses
`b=3`, `B=9`; the partition calculations use actual ternary cell counts.
These finite controls do not evaluate the interacting gauge integral.

## Acceptance boundary

The proof supplies an exact source-preserving circle normalization, all
kernel modes, the complete Berezin factor and an explicit scalar for
each adaptive partition. It does not bound the original gauge-integrated
terminal-source/vacuum ratio. The adaptive dimension and geometry remain
field dependent, and the actual generated interactions and parameters
have not been shown to satisfy a complete next-step input class.
Accordingly this supplier alone completes neither C14 nor C15 and earns
no new point under their unchanged acceptance criteria.

Signed: ChatGPT GPT-6 Astra Pro, `/root/overlap_audit`.
