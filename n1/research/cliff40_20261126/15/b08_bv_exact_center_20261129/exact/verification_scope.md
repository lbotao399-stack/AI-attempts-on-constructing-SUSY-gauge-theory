# Exact fine-factor verification scope and development record

Author: ChatGPT, GPT-6 Astra Pro, `/root/exact_fine_38`.
Human operator: Li Botao.

The primary read-only command is

```sh
python -I -B exact/verify_exact_fine_elimination.py
```

It compares its complete exact output to
`exact_fine_elimination_certificate.json`. The explicit
`--write-certificate` option was used by the author to freeze that receipt.
The result has four scientific groups and 24067 internal assertions. The
assertion count includes polynomial and matrix equality checks; it is not a
count of independently proved physical estimates.

1. **Complete Wilson fine matrix.** A one-spatial-site fine Wilson matrix
   keeps all four spinor positions and all three adjoint colors, with three
   pairwise noncommuting spatial adjoint links. The matrix is nonnormal.
   Every fine pivot is checked at the two original mass-cap endpoints and
   zero. At zero its normalized fine Pfaffian is 1682, its bare-mass
   derivative is 2870, and its selected original left-link derivative is
   -452. The derivatives are compared with independent complementary
   Pfaffian derivatives and the trace identity. This is not the original
   period-36 geometry or its signed Ward observable.

2. **Retained kernels and contacts.** Two separate eight-Grassmann-position
   algebra histories have zero full and retained vacuum Pfaffians but
   nonzero ordered source coefficients. All four source outputs and both
   original-form spinor readouts are kept. Exact pair elimination is compared
   against a division-free Pfaffian recursion and direct Grassmann
   multiplication for two, four and six ordered fermion insertions. Complete
   mass and gauge jets are checked, including explicit source-row changes.
   A same-history multiplication fails the two-history product check.

3. **Polynomial and even-source convention.** With independent formal mass
   and link variables, every fraction-free entry equals its complementary
   Pfaffian polynomial. The full source coefficient has no remaining variable
   denominator at a retained kernel. A direct ten-variable Grassmann check
   fixes the negative two-external-source coefficient in the even exponent.
   A separate regular two-history fixture checks the full connected mass
   response and detects omission of the normalization contact.

4. **Schur complements and exact work counts.** All 62 nonempty proper
   collections of charge pairs of the nonnormal Wilson fixture are checked
   by independent principal-block Schur formulas. This covers all 720 pair
   orders. Hermitian lower bounds are checked by exact Sylvester principal
   determinants, and the inverse-block identities are checked exactly. Dense
   and spatial-plane arithmetic formulas are checked by finite sums before
   their exact period-36 integer counts are recorded. These are fine-factor
   arithmetic counts, not an observed speedup of a full gauge integral.

The independent analytic review of this theorem and its separate replay are
in `../signed/review_exact_fine_elimination.md`. The reviewed proof SHA256 is
`5721ef97a343d784ca38d410c33c50365b79f77a53d178b1797317e47be27c95`.
The reviewer uses a different full Wilson fixture and a symbolic condensation
check, and records 115 assertions without adding primary science groups.

During development, an auxiliary source pair chosen for the symbolic
retained-kernel check had a zero coefficient because its two source rows
were dependent on the surviving kernel pair. An assertion asking that
particular auxiliary coefficient to be nonzero failed. The source row was
changed to an independent auxiliary row, and the complete checker was rerun.
No original physical source, theorem, or acceptance criterion was changed.
The two-history fixture's `c` sink is distinct from the probe, so it tests
the separated-source algebra instead of an equal-row covariance. The final
certificate contains all resulting values.

The independent Haar-review replay initially used a Python division in the
Gamma argument that could construct a floating literal. It was replaced by
an exact SymPy rational before freezing the independent replay; all final
review computations use exact integer, rational, or symbolic arithmetic.

Neither this checker nor its review performs the original physical gauge
integral, proves a physical determinant margin, constructs an admissible
tuned family, or earns a score increment. The new result is the uniform
exact fine-block theorem; the integrated orientation problem remains open.
