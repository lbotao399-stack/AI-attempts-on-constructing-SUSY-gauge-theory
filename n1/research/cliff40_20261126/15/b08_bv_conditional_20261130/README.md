# B08: conditional covariance and complete mass comparison

30 November 2026. Human operator: Li Botao. Actual AI system:
ChatGPT, GPT-6 Astra Pro. Issue 149, task cliff40-15, independent
Wilson–Majorana BV/QME workstream, existing PR 239.

Input: `68306a29bb3d471f80a9a26ea6eef71748582087`, tree
`861cfa68c2399b576c5045c969661a8b6559d950`.
Reviewed value **1011/25 = 40.44**. Target **809/20 = 40.45 remains
unproved**. The original acceptance, direct Ward lane and ledger are
unchanged.

## Proved calculation

The [complete conditional calculation](conditional/complete_conditional_current_covariance.md)
disintegrates the original current probability into transfer-gap
fibers while retaining both spatial-parity channels, every momentum
orbit, both original thermal arcs and all ordered equal-eigenvalue
transitions. Its denominator is the actual integrated current
`Z_N c2`, rather than a substitute current or an absolute coefficient
estimate. Equations (6)–(7) separate the two between-gap covariances
from the conditional electric source covariance. Within a fixed gap,
the latter is exactly twice the product of the two actual parity
probabilities times the difference of their complete conditional
electric/current means.

Conditioning additionally on parity makes the gamma-zero response
constant in that fiber. It does not cancel the covariance between
the two retained parity classes. The [complete signed scope](signed/complete_conditional_signed_scope.md)
also checks the inherited coherent adjoint: reversing a transition
reverses its gap and its gamma-zero sign together, so their product
with the odd thermal factor is invariant. That identity supplies no
extra cancellation at a fixed positive gap.

Here `mean` denotes the exact complete-current weighted sum defined
in equation (3) of the conditional calculation. The second gap
moment entering its bound is the original trace identity

\[
\operatorname{mean}_{c_2}[\sinh^2 E_{rs}]
=\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}.
\]

Equation (11) gives an actual-current-normalized upper bound for
the conditional contribution to `P/(Z_N c2)^2`. Its two nonnegative
factors are the complete gap-weighted conditional variance of the
gamma-zero sign and the complete electric Gram minus the mean square
of the conditional electric/current mean. The latter is an upper
bound for the scalar conditional variance: it retains the entire
electric norm even at transitions where the full-current matrix
element is zero. The source and variance are not identified.

At every admitted `N`, the three separations `t-2`, `t`, `t+2` lie
in the original two-arc trace domain. The calculation neither assumes
a positive lower transfer gap nor obtains thermal summability from
a one-slice inverse. Its physical trace ratios and signed means
have not been evaluated. To certify an endpoint sign, the actual
between-gap term must dominate the bound with its correct sign,
or the signed conditional term itself must be evaluated.

## Two admitted masses before estimation

The [complete two-mass calculation](mass/complete_two_mass_center_resolvent.md)
first telescopes all four original joint-center source products.
Each contributes the two endpoint mass responses, giving eight
terms with the original Wilson sinh factor and coefficient `1/4`.
The two physical endpoint integrals still use the same mass in
each of their two independent histories. No mass profile between
slices is introduced.

For two admitted masses, the complete resolvent identity is

\[
\frac{D_W(m_+)^{-1}-D_W(m_-)^{-1}}{m_+-m_-}
=-D_W(m_+)^{-1}D_W(m_-)^{-1}.
\]

It is applied to the entire Pfaffian-times-propagator coefficient.
Equation (4) keeps both the Pfaffian-density difference and the
propagated scalar insertion. Equation (7) computes their combined
continuation on every singular chart by the exact finite Grassmann
mass shift through all `6N^4` possible scalar factors. It includes
all original four- and six-gluino contact coefficients. The summands
with inverses are not separately assigned values at a kernel.

Equation (10) additionally keeps the finite difference of the actual
positive divisor `(Z_N c2)^2`. Equivalently, equation (11) displays
the full mass-averaged signed pairing of the four scalar-inserted
longitudinal/electric products and the actual-current normalization
contact. At a numerator zero only that final normalization contact
vanishes; the four source products remain. The finite scalar Ward
contact identity retains the cancellation of the apparent bare
Wronskian mass slope.

Positivity of the source-free canonical density does not sign these
inserted products. The exact kinetic-centered density order is
distinguished from the mass-dependent change to the transfer used
for the source marks. A signed two-mass displacement would still
need an actual endpoint sign anchor to prove a bracket.

## Same-mass determinant and retained residual

The inherited `G_+=-partial_0^c c2` and Wronskian `W` are strictly
positive. With the inherited complete electric derivative norm `A`
and signed electric–magnetic contraction `C`, the exact relation is

\[
\delta=\frac{W(A+C)}{G_+}+\frac{c_1P}{Z_N^2G_+},
\qquad
P=0\ \Longrightarrow\
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\]

A nonzero signed electric mean at those same masses excludes common
zeros. Either sign is permitted; a quantitative determinant margin
controls the absolute value of the entire product. Neither a zero
covariance nor positive electric norm supplies that mean.

The original gamma-zero-weighted two-history residual retains

\[
(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2,
\qquad
(\lambda_r-\lambda_s)^2
=4\lambda_r\lambda_s\sinh^2(E_{rs}/2).
\]

Its disintegration therefore retains the complete conditional
means of `lambda_r lambda_s` in both parity channels. The ordinary
numerator-zero relation does not cancel this different covariance.

| Original required conclusion | Result here |
|---|---|
| Signed physical numerator values at two admitted same-family masses | Not established |
| Nonzero signed electric mean and determinant margin on the feasible zero set | Not established |
| Original admissible sequence with `N |P / widehat delta|` tending to zero | Not established |
| Original physical output-coupling and selection quantifiers | Preserved; not discharged |

The exact family remains `3 | N`, `N >= 36`, `t=N/3`,
`|m| <= 1/2592`, `beta_N=4 log N`. Both electric boundary pieces,
magnetic channels, the original complete Pfaffian, all source,
Wilson, density and cubic contacts, both arcs and independent
histories remain. No original criterion is weakened and no
positive electric–magnetic cross is added as a requirement.

## Verification, attribution and preservation

The two primary components each have one joined exact algebra
verifier and a deterministic receipt. They check complete
contraction identities and a full finite Grassmann coefficient
identity; they do not assign physical transfer eigenvalues or
evaluate the interacting gauge integral. The full packet gate is

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_conditional_20261130/verify_packet.py --replay
```

The [work packet](WORK_PACKET.md) records contributions. The
conditional and mass calculations receive distinct internal AI
analytic reviews by each other's authors; the signed acceptance
review discloses its auxiliary integrability contribution.
These are not external human reviews or formal verification.
The [acceptance record](acceptance/acceptance_review.md) preserves
all original clauses. Two primary groups, zero diagnostic groups
and zero new completion credit are recorded.

Whole inherited sources are bound to the complete input tree in
`input_provenance.json`. No inherited scientific source, program,
receipt or workflow is changed. Only the discussion append and
the generated global research index modify inherited leaves;
the other 4563 inherited leaves are preserved. The unchanged index
generator runs against the full planned filename inventory and
complete pinned title texts, and hosted CI checks the actual full
repository. The mutable global index is not frozen into the
scientific manifest. The existing PR 239 continues by a fast-forward
commit; no merge, Issue closure or scoring change is part of this
packet.
