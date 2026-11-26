# Separate review of the complete reference signal-window calculation

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Author of the reviewed new calculation: `/root/b08_physical_slope`.
This is a separate internal AI review. I authored the preceding
all-period reference lower bound used as an input; that relationship
is disclosed here. This is not external human refereeing or formal
proof-assistant verification.

**Decision: accepted at the stated complete-reference scope.**
The new upper bounds and the resulting two-sided characterization of
a uniform canonically scaled reference margin are supported. No
interacting determinant, physical slope or B08 trajectory is proved.

## Analytic review

I independently expanded the Wilson dispersion difference in (7).
The terms are `(2+a-1/a)w+2 sum_{i<j} v_i v_j`, with `a=1+m`
and `v_i=1-cos(k_i)`. They are nonnegative throughout the original
signed cap. This proves the exact lower energy `|log(1+m)|` for
every spatial mode; it is not a continuum-dispersion replacement.

The full four-spinor temporal numerator in (9) has both thermal
images. Its scalar and spatial coefficients satisfy the exact
identity (10), so each image has the stated `3/(2b)` bound.
The full pole-curl norm counts all three electric and all three
magnetic planes. The six-plane bound, color factor three, four-spinor
trace and all 36 plane pairs justify the deliberately loose factor
15552. The definition of `S_mu` in the original Ward source has no
extra missing factor two. The centered-difference multiplier is
applied to each image before estimating, rather than to a pointwise
upper bound.

The clover polynomial contact is supported at time distances at most
one. For every stated `3|N, N>=9`, all three arguments `N/3` and
`N/3 +/- 1` avoid that support. This correctly retains the reason
the preceding theorem excludes `N=6`.

The spatial inequalities hold on the entire centered momentum cube.
In particular `2 arsinh(x)>=x` for `0<=x<=sqrt(3)` follows by
integrating its nonnegative derivative, and gives the declared
lower energy. The max-norm shell count is exactly `24r^2+2`.
The four geometric moments and their two shell budgets are exact.
Every high-momentum Wilson mode remains in the original sum before
the outward infinite-lattice comparison.

I checked the compact harmonic mode against equations (12)–(13) of
the pinned reference determinant proof. Its electric and magnetic
covariances are `-2/N` and `1/N`, and its largest undifferentiated
trace coefficient is 36. The finite powers of `1+m` give the
stated bound on both mass signs; the zero mass value is taken
directly. The constant compact term was not omitted.

The numerical coefficients (26)–(28) follow from these full bounds.
The prior lower bound (30) and the new exponential upper bound give
both directions of (29). The conclusion concerns a nonzero uniform
margin for `N^9 delta_ref`. It does not prohibit comparisons that
track smaller signals. The consequence for a negative `c/log N`
bare sequence is explicitly conditional on such a sequence, and
does not assert that the interacting determinant has the same
decay. A compensating interaction and its complete marks remain
necessary when changing the reference mass.

## Replay and source scope

I independently executed:

```sh
python3 -I -B verify_reference_signal_mass_window.py --check
```

from this component. It exited zero and reported 2349 exact checks,
including 320 complete Wilson-dispersion fixtures, 144 thermal-image
cases, full four-spinor Clifford matrices, all shell constants and
four immutable source identities. The finite checks support their
listed algebra; the all-period argument is the analytic proof above.

PR81's existing ordered roots and PR163's fixed-period results are
credited as prior work. The original condition, common physical
partition cancellation, fixed-bare versus fixed-output distinction,
and B08 open / Wilson score40 status are preserved. The accompanying
receipt pins the reviewed proof, program, registry and certificate.
