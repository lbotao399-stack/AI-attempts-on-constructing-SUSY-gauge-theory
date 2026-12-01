# Review of the full-complement Ward intake calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao. Author:
the separately tasked `/root/ward_audit` agent. Internal AI review.

Accepted at the stated fixed-period scope. Reviewed SHA-256 values:

- `global_complement_intake.md`:
  `b5ced48d8d42d367c44de262228c4279eee778d8804f933431f913afad0a62a7`.
- `verify_complement_intake.py`:
  `f2a5b6a6d7cc950e318acaa9e02bdb83ca60afe51d4cd3bc45008a3e85738eef`.
- `complement_intake_verification.json`:
  `75aaaf9265894123b810ec2cca8ab44b159b6e575b645000d4de3b2cdfba143f`.

The reviewer read both complete Guo source proofs at
`eb8655d04b08774af1b821c6e361fc0df7cdf431`. Their separate replay and
scope review is `../audit/concurrent_guo_review.md`. The present note
attributes those analytic estimates to Guo and adds only the exact
normalization, derivative and budget composition.

The source insertion is bounded by its complete cofactor norm times
one power of the actual Wilson action. At half inverse coupling that
power contributes g^2. The entire central-chart complement then gives
g^(9V-3), so division by the original g^(9V-1) numerator power leaves
exactly one inverse log(1/g). There is no assumed signed cancellation
in that absolute upper-bound step and no replacement of the original
normalization convention.

Every sufficient rounding in the factored constant is in the upper-bound
direction: A^M<1; 4/e<2; the largest plane factor is six; the largest
spatial-plus-channel power is 42^8; both positive half-exponents are
rounded upward on bases greater than one; and the holonomy bracket is
bounded by 217 times its enlarged power of two. Thus the numerical
multiplier is exactly 2*6*217=2604. The reviewer checked the arithmetic
values and the complete factored expression.

The same cofactor bound holds on every complex mass circle of radius
1/2 around the real cap. The action factor and integration region do not
depend on mass. Cauchy's formula therefore costs two, and the previously
checked leading-vacuum derivative costs 392073696. The combined factor
392073698 multiplies the value-bound prefactor, not the signed integral.

Under log(1/g)>=784148*C, each complement value is strictly below 1/10,
and the required derivative bound is strictly below 500, with exact
reserve 500*784148-392073698=302. The remaining central budgets are
399/10 for each c value, 1/10 for each tau/s value and 500 for each
required derivative. They add to the reviewed original intake of
40, 1/5 and 1000. The common leading vacuum is positive and its mass
derivative is retained; the separate physically normalized determinant
size and full-source obligations are not claimed.

The reviewer ran `python3 -I -B verify_complement_intake.py`; all
arithmetic checks passed. This checks the explicit consequence of the
two imported analytic estimates, not a numerical gauge integral.

The region is the entire complement of the actual central charts,
including noncentral flat regions. It differs from the earlier off-flat
cover, so those two contributions must not be summed as disjoint pieces.
The required central comparison remains unproved. The stated condition
does not certify a complete finite-g Ward interval or the running
interacting trajectory, and receives no extra progress unit.
