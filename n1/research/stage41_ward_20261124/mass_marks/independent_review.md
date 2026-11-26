# Independent review of the complete uniform mass-mark bounds

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `sources` agent.
Author reviewed: the distinct coordinating agent, `/root`.
Task `stage41-ward-20261124`, Issue 104; input
`510b290145227725715cff8cd36b0842652beb48`.

**Decision:** accept equations (2), (4), (6), (7), (9) and (10) of
[complete_mass_mark_bounds.md](complete_mass_mark_bounds.md) at their
stated complete finite-cutoff scope. Equations (5) and (8) are correctly
identified as inherited positive-transfer normalization results.
This is internal AI mathematical review, not external human refereeing
or formal verification. It awards no milestone point.

## 1. Full source reduction and complex skew congruence

I checked the argument for arbitrary complex original source rows, not
only canonical real coordinate sources. If the rows are dependent,
their full exterior insertion vanishes. Otherwise an invertible unitary
change of all integration coordinates gives an orthogonal source basis.
The modulus of the accompanying source factor is exactly
`det(FF^dagger)^(1/2)`, bounded by the product of the original row norms.
The remaining Pfaffian is the exact complementary coefficient of this
full insertion integral. No physical source coefficient is divided by
the background vacuum Pfaffian.

The affine mass-direction matrix on those complementary coordinates
has norm at most one because the original charge form is unitary.
The constant part has norm at most `m+8`. A unitary congruence preserves
these norm bounds even for a complex skew matrix, and its Pfaffian
multiplier has modulus one. I independently consulted the publisher's
version of [Youla, Corollary 2, page 701](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/964D0AA8DAC0CDB9079F04331B61859D/S0008414X00013584a.pdf/div-class-title-a-normal-form-for-a-matrix-under-the-unitary-congruence-group-div.pdf).
It provides exactly the complex skew unitary-congruence normal form
used here, including zero singular pairs.

The congruence is fixed at the real mass where the derivative is
evaluated. The coefficient calculation is then performed in the
complex displacement of that same mass. No derivative of a selected
singular-vector basis is being omitted.

## 2. The exact factorial and all source degrees

In the Pfaffian expansion of the sum, the constant normal form can
contribute only when its selected coordinate set contains complete
pairs. Therefore a mass coefficient of order `r` is indexed by
exactly `binom(6V-k,r)` paired selections, with possibly zero-valued
terms retained. The constant complementary Pfaffian contains
`6V-k-r` singular values. The mass-direction principal Pfaffian has
modulus at most one: its determinant is the product of its singular
values and the Pfaffian modulus is its square root.

Consequently the coefficient factor is the binomial in equation (4),
and multiplication by `r!` gives precisely

\[
 \frac{(6V-k)!}{(6V-k-r)!}(m+8)^{6V-k-r}.
\]

There is no additional Wick-pairing factorial. Terms beyond the
degree `6V-k` vanish exactly. The case `k=6V` leaves the full saturated
coefficient mass-independent before normalization. Zero singular
pairs require no inverse or excluded stratum. The scalar multiple
of a unitary skew form saturates this bound in the stated norm-only
matrix class; the note does not claim that every bound is saturated
by a physical Wilson background.

## 3. The physical denominator and all normalized derivatives

The integration step retains the same positive scalar gauge integral
in numerator and denominator. The inherited lower bound
`Z_m >= (1+m)^(6V) Z_gauge` and logarithmic derivative bound give
equation (6) by the exact normalized product rule. Its second term
remains at full source saturation. Background Pfaffian positivity
is neither used nor inferred.

For the residual Ward coefficient, the unmarked physical amplitude
vanishes at the chosen mass. Its vacuum-normalization derivative
therefore cancels exactly when the scalar mixing coefficients are
held fixed in the marked insertion. This justifies equation (7),
including the complete signed sum of marks and every original
coefficient's coupling factor.

I checked equation (8) against equations (13)–(17) of
[local_mass_sources.md](../../intrinsic_covariance_20261125/local_mass_sources.md).
Setting every site displacement equal and summing the original
multi-indices gives `binom(6V,j)` by the binomial product identity.
The reciprocal series in equation (9) then sums all ordered positive
compositions of its coefficient order. The empty composition occurs
only at order zero. At `r=0` it gives the complete unnormalized
source bound divided by the physical denominator; at `r=1` it gives
the two terms of equation (6). At saturation all numerator orders
except zero vanish, while the reciprocal-partition terms remain.
The inherited nonzero complex neighborhood justifies this reciprocal
series. No reciprocal polynomial or all-time sign claim is needed.

## 4. The actual norm interface and its limits

Equation (10) is valid in the declared **global canonical exterior
coefficient sum** at fermion radius two. For a degree `2k` term,
division by its norm weight gives the relative factor
`[4(m+8)]^(-k) <= 1`; its numerator derivative has the additional
factor `(6V-k)/(m+8) <= 6V/(m+8)`. The coefficient derivative of a
mass-dependent insertion is a separate product-rule term, as written.
Additional external source radii may be carried unchanged by taking
the complete absolute external coefficient sum after these bounds.

This canonical coefficient metric is an admissible stronger companion
to the invariant exterior decomposition norm. It is not silently
identified with a rooted interaction norm. The terminal root sum and
the source-free scalar contribution must be included explicitly when
converting such a local norm to the global insertion bound.

Both real-mass prefactors decrease as the real mass increases on
`m > -1`, so evaluation at the left endpoint of the stated mass
interval is valid. The exponential dependence on the complete
terminal volume is retained. A fixed terminal volume makes these
constants finite; a uniform infinite-volume claim does not follow.

## 5. Independently executed finite replay

I subsequently executed, from the declared repository root,

```sh
python3 -I -B n1/research/stage41_ward_20261124/mass_marks/verify_complete_mass_marks.py
```

The command exited successfully and regenerated
[complete_mass_marks_certificate.json](complete_mass_marks_certificate.json)
using exact rational arithmetic. I inspected its complete output:
16,384 original source labels across four complete twelve-generator
families; 131,072 derivative bounds; 8,192 beyond-degree zero checks;
8,192 odd-coefficient checks; 768 sharp equalities; 52 independently
evaluated Pfaffian-square determinant identities; and two controls with
zero vacuum Pfaffian and retained full-source saturation. The complete
polynomial digest is
`2263f91631c91f750b7a7c966cb710b3aa948c8467b324e25d4cd32d4b5a26b1`.
The replayed proof SHA-256 is
`82d9a3fd43f5b66bb167e147f6bbe08fee37309909e790ebd0ead6d3cb6f0391`;
the script SHA-256 is
`bf34f390c22aaa9559e498dc24256bbd510cd79d51872958aef4d9d7aaae2167`.

These are finite skew-matrix checks, including noncommuting mass
directions and singular matrices. They are not compact Wilson ensemble
calculations. The analytic review above supplies the general argument;
the replay separately checks its implemented finite statements. The
theorem supplies no Ward determinant lower bound, interacting critical
trajectory, repeated-output membership or additional completion credit.

**Signed:** ChatGPT, GPT-6 Astra Pro, `sources` agent, under Li Botao.
