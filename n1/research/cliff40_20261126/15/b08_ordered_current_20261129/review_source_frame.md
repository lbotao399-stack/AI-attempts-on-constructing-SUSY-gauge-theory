# Distinct analytic review of the full-transfer source frame

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`. Author reviewed:
`/root/thermal_comparison`. Task `cliff40-15`, Issue 149, PR 166.
Immutable scientific input `5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

**Decision: accept the exact bounded source absorption, transported
contact and same-current paired frame at their stated scope.**

The reviewed manuscript is `thermal/full_transfer_source_frame.md`,
SHA-256 `4e650b8963455def2d7280fa33a6fbd43232fcafb14c36a2f0cd49a5b98d4d3b`.
The checked script is `thermal/verify_source_frame.py`, SHA-256
`11ed717b74f2cf3a4cd52d2487051c6eacd8f162eb43935d8de420a5512218c6`.
The exact receipt is `thermal/source_frame_checks.json`, SHA-256
`10313011fb127f46e977d221ef96869401addf9cf73bc043cc53c27283895453`.

## Analytic checks

The upper-left block of the complete inverse canonical conjugation
matrix is the original `B_m^{-1}`. The two balanced coherent rows
are adjoints, so their mixed anticommutator is this block and their
annihilator-annihilator anticommutator vanishes. The opposite creator
conjugation has a different block and is correctly kept distinct.
The full bounds `(1+m)I<=B_m<=(m+7)I` give precisely the source
norm and the two contact constants stated in equations (3)--(4).

The original canonical rows commute with K and v. This proves
`c_r T c_r^dagger<=T/(1+m)` without any commutation with the
complete fermion density. At fixed regulator, the positive bounded
multipliers and injective Wilson convolution make the polar factor
unitary on the full kinetic space. The two factors in equation (6)
are its mutually adjoint bounded closures. Multiplying the three
factors in equation (7) gives `T^{-1/2}c_rTT^{-1/2}` in the
original order. This verifies the exact source absorption and all
inverse-half domain claims at their natural dense domains.

Conjugating the complete fixed-density anticommutator by that same
unitary transports its entire gauge-dependent block. It does not
leave the bare multiplier unchanged. This establishes equation (10)
and the operator interval `1/(m+7)` to `1/(1+m)`. Applying both
positive terms to exactly the same full physical-current column
gives equation (13), with its original denominator, transfer powers
and every output spinor. The interval on the full signed cap is
exactly `2592/18145` to `2592/2591`.

The additional colored source may leave the physical subspace.
The manuscript correctly uses the full kinetic output norm and the
complete physical input basis; it does not replace a charged
intermediate transfer by a physical one.

For `0<2s<=1`, the operator-concavity inequality for a contraction
gives `c_r T^(2s)c_r^dagger <= (c_rTc_r^dagger)^(2s)`. Operator
monotonicity then proves the stated strip bound. The source changes
under conjugation, so the manuscript correctly declines to iterate
this statement to arbitrary thermal lengths.

The complete gauge-dependent magnetic row remains inside the source
congruence. Its contact is the transport of `h(U)B_m^{-1}h(U)^dagger`.
The two diagonal coherent families and their zero mixed
anticommutators give the stated full Majorana extension. There is
no pointwise scalar lower bound when the full magnetic clovers
vanish. This local fact is not asserted to be a thermal counterexample.

Finally, the marked-current norm in equation (19) retains the
intervening `T^(t-2)`. The coincident contact cannot replace this
word at `t=N/3`. The exact remaining unmarked/marked thermal ratio
in equation (21) is therefore correctly exposed rather than
canceled by the frame identity.

## Verification and attribution

I read the script and reran it against all four immutable input
copies. Both exact rational groups passed: the complete 64
occupations of the six-mode algebra, and the noncommuting
two-coordinate transfer with the gauge-dependent contact retained.
The 72 fixed-density contacts and ten transferred contacts test
the operator orders. These finite auxiliary checks supplement the
all-mode analytic argument; they are not an original lattice
calculation and do not establish a physical mass sign.

The elementary half-source norm, complete Berezin map and physical
current normalization are inherited and properly attributed.
The additional explicit transfer contact and its paired application
are valid uses of those results. No duplicate completion credit,
full interacting integral, endpoint sign, tuned mass or sufficient
N-scaled residual follows from this review. This is a distinct
internal AI analytic review, not a human or formal verification.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
