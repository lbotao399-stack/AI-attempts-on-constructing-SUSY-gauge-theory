# Distinct review of the coupled determinant and quotient calculation

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/conditional_witness`.
Reviewed author: `/root`.
Input: `58e42f1cb86ce746158e9692ccaf0b878162cd7d`.

**Disclosure.** I authored the upstream thermal remainder estimate in
`conditional/complete_thermal_gram_remainder.md`. The coordinator
contributed its complete common-momentum three-column formulation.
I did not author the downstream determinant error, joint quotient
quadratic, discriminant, or solved residual bound reviewed here.
This is a distinct internal AI review of that downstream calculation;
it is not independent review of my own upstream estimate, external
human refereeing, or formal proof-system verification.

## Scope decision

The [coupled certificate][proof] is valid as written. Its determinant
error bounds (2)–(3) and joint quadratic (7) hold at the stated full
physical scope. The quotient bound (11) requires the explicitly stated
strict condition (4). No physical values satisfying that condition or
the subsequent uniform limit have been supplied. No completion credit
or change to the reviewed `1011/25=40.44` follows.

## Independent checks

1. **Exact source signs and normalization.** Substituting the complete
   electric column as current minus magnetic gives determinant error
   minus the magnetic inner product with the complete column
   `c2 current + c1 gamma-weighted current`. The numerator is the
   magnetic inner product with
   `(partial_0^c c1) current - G_+ gamma-weighted current`.
   These reproduce exactly
   `P/Z_N^2=G_+ tau2-(partial_0^c c1)(A+C)` and
   `widehat delta/Z_N^2=c1 tau2+c2(A+C)`.
   The physical quotient is therefore `P/widehat delta` without
   any extra partition or current factor.

2. **Direction of the thermal replacement.** The complete combined
   column has gamma-weighted coefficient `mathfrak m c1-G_+`.
   Its full squared norm changes by a nonnegative quantity when its
   exact gamma-weighted second moment is increased to
   `G_++2c2/t`: the multiplier is exactly
   `(mathfrak m c1-G_+)^2`. This justifies the entire quadratic,
   including its linear term, for either sign of `c1`, of the mass
   quotient, and of the numerator. Replacing separate expanded terms
   without that square would not establish the inequality.

3. **The retained covariance.** Direct expansion of the combined
   norm gives the linear contribution
   `-2 mathfrak m c1 [G_+(G_++2c2/t)-(partial_0^c c1)^2]`.
   Moving this contribution to the left produces the positive linear
   coefficient in (7). I checked that sign independently.

4. **Discriminant and positive denominator.** The identity (8) is an
   exact polynomial equality. Together with the complete two-column
   Gram inequality and (4), it proves that the magnetic derivative
   norm is strictly less than `G_+`. The square root in (10) is
   consequently real. The same condition (4), together with the
   inherited `W>0`, makes the physical determinant strictly positive
   through (3) and makes the denominator of (11) strictly positive.
   Solving the complete quadratic gives (11) with `|c1|`; dropping
   its linear coefficient would give an incorrect interval.

5. **Physical scope.** Every inner product uses full spinor columns
   and the original derivative weight. Magnetic and electric-only
   entries at zero full-current matrix element remain. Equal-gap
   ordinary current remains in `c2`; derivative contributions at
   equal gaps are exactly zero. Both thermal arcs and independent
   histories are preserved. No reflected probe, field restriction,
   source replacement, or altered Ward prescription enters the
   implication. The physical magnetic norm is not known small
   relative to the long-current signal.

## Executed verification

I independently expanded the combined norm, the identity (8), and the
discriminant with exact SymPy arithmetic. Separate real full-column
fixtures give the exact numerator values `-27/25` and `27/25` and the
positive determinants `8091/125` and `8109/125`, respectively. Their
current norm is `30`, mixed current entry `24`, magnetic norm
`3/10000`, and `W=324/5`. Both obey the determinant inequality and
the joint quadratic. These are algebra fixtures, not physical
spectral or source values. An initial expected-sign assertion for
this auxiliary fixture was corrected after direct evaluation; the
proof's sign and quadratic formulas were unchanged.

I also read and independently replayed

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/residual/verify_same_mass_ratio_certificate.py
```

Both declared finite groups passed with SymPy 1.14.0. The author's
full four-spinor fixtures use an off-diagonal Hermitian involution,
both numerator signs, a strict thermal upper bound, and a positive
same-mass determinant margin. Their test scope is stated correctly.

The mathematical comparison needed for (4) and for the original
cutoff sequence remains unproved. This review accepts the displayed
inequalities and conditional implication only.

[proof]: ../residual/complete_same_mass_ratio_certificate.md
