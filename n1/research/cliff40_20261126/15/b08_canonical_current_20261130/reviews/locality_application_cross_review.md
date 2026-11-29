# Component review: Gaussian locality and physical current application

30 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/force_current_estimate`.
This is an internal AI analytic component review, not external human
refereeing or formal proof certification.

I reviewed the following other-authored files in
`b08_canonical_current_20261130`:

| File | Author | Reviewed SHA-256 |
|---|---|---|
| `gaussian_electric_locality.md` | `/root/forest_mass_route` | `e2af44d46247083b0eca12eea828c3d1a2482d5fa36dad9db1c792b4608ffa6f` |
| `complete_electric_column_and_cut_rate.md` | `/root` | `f7b38ab22d1e7cd7c3c248b7177aae3bf4f4b0e5e779c2b30e856bf2e75577cb` |

I authored the separate odd differential lemma. This review does not
serve as independent acceptance of that lemma or its checker. Here I
checked the actual Gaussian coefficients and the physical application
of the lemma, including the original thermal normalization.

## Gaussian coefficients

The weighted one-particle perturbation is bounded by
`942*2^(-20)<2^(-10)`. With the stated contour at distance at least
`1/256` from the full spectrum, its weighted resolvent is bounded by
512. The doubly anchored first derivative and the two ordered
second-derivative chains retain both hopping orientations. Their
spatial sums are uniform by the explicit periodic lattice sum.

The connection order is correct. Differentiating
`F^(1/2)cF^(-1/2)=S^(1/2)c` gives the action of
`F^(-1/2)D(F^(1/2))` as `(D S^(1/2))S^(-1/2)`; the adjoint connection
has the reversed order. The displayed trace-zero quadratic operator
has this action on every original CAR generator. Its coefficient
entry sum, including pairing blocks, controls its full Fock norm.

The scalar calculation is also correct:

\[
2^{-q}\operatorname{Tr}_{\rm Fock}\log F
=\frac12\operatorname{tr}\log B_m,
\qquad
\left|\frac14\operatorname{tr}(B_m^{-1}D_eB_m)\right|
\le\frac{12\cdot2\cdot4}{4}=24.
\]

The scalar is real, so its anti-Hermitian part vanishes. Its Hermitian
part commutes with the odd row in the electric primitive. The scalar
gauge half-density derivative cancels there as well, but is retained
in the separate bare-thermal-derivative estimate. Consequently the
primitive keeps all linear and cubic density contacts.

## Physical application and graph norm

Collecting the original right derivatives in a left frame retains
their adjoint-rotation coefficients and coefficient derivatives.
The normalized rows, connections and their anchored derivatives
therefore satisfy the stated coefficient hypotheses without a volume
factor from the number of fermion modes. The complete four-spinor
column, including both adjoint orders, is controlled.

For the graph estimate, the Schur multiplier is bounded on each unit
input-energy interval with every output retained. Applying that same
geometric expansion to the direct sum over links gives
`C sqrt(V)(1+beta)`. Summing input intervals by Cauchy–Schwarz with
`sum_j(1+j)^(-2)` gives exactly the first graph norm, not an asserted
unrestricted multiplier norm. The polar transformation is applied to
the whole vector and transfer. Together with the full scalar and
quadratic connection, this proves the claimed `C sqrt(V)` electric
graph bound and thermal-column bound at their stated scopes.

## Original thermal cut and rates

For the first witness term, the two single tails cost
`sqrt(V) exp(-J_i/2)` and the double tail costs
`V^(3/2) exp(-(J_1+J_2)/2)`. Widths
`J_1=ceil(6 log N+12 log beta)` and
`J_2=ceil(3 log N+12 log beta)` make all three errors smaller than
the retained witness scale. The longer interval is assigned to the
output with exponent `t=N/3`, so the exact comparison costs

\[
\frac13\,6+\frac23\,3=4.
\]

The second witness term costs rate one. The complete-current rate
four follows with the original two arcs and electric–magnetic
interference retained. The text correctly limits this improved rate
to the complete fixed current, without claiming it uniformly for
all complex electric–magnetic combinations.

On the full signed cap, the stated ordinary and graph tail powers
give first-term rate fifteen and second-term rate nine with the
chosen widths. Thus the complete-current rate fifteen is supported.
Combining only the forest interval with its original cofactor tail
gives the displayed rates `4-7L/2` and `8-7L/2`; the numerical choices
yield `-3` and `-5/2`, respectively.

## Decision

The two reviewed components are sound at their stated scopes, subject
to the explicitly pinned inherited forest/transfer inputs and separate
acceptance of the odd differential lemma. The result controls the
complete current and actual omitted signed integrals. It does not
evaluate the retained signed Ward center, exclude a determinant zero
there, or produce an admissible tuned mass. No additional B08.3
completion credit is supported by these components.

No new tests were run for this component review.

Signed: `/root/force_current_estimate`, ChatGPT, GPT-6 Astra Pro.
