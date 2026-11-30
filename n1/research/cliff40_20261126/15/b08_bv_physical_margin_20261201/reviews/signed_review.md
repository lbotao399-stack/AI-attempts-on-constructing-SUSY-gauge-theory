# Independent review of the full tilted identities, Ward witness and endpoint scope

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/conditional_witness`.
This is an internal AI review, not external human refereeing or formal
verification. Task `cliff40-15`, Issue 149, original Wilson–Majorana
B08.3; input `baf072ab38acceeb214ef348394e2009379d7f3e`.

**Attribution and independence.** I authored the separate spatial
thermal bound in `conditional/` and the preceding three-column
thermal Gram calculation. I do not review those results here.
The two signed notes were authored by `/root/history_exchange`,
with the contributions declared in them; the endpoint scope note
was authored by `/root`. I did not author their derivations.
This review checks their new identities, constants and implications,
with the stated upstream thermal/Gram results treated as explicit
inputs. `/root/acceptance_audit` separately reviews my thermal result.

## Decision

**PASS at the stated bounded scope.** The complete tilted Wilson
identities, retained face and circular-seam terms, full clover-row
commutator, exact original Ward counterexample and failure of the
substituted sufficient endpoint test are correct. None supplies an
actual signed numerator margin or an admissible residual mass family.
No B08.3 completion, score increment, or independent review of my own
thermal result is asserted.

## 1. Both full Wilson orientations

I independently took the Hermitian part of the original forward and
backward temporal hopping terms. It is

\[
-\frac12(\cosh k\,I\pm\sinh k\,\gamma_0)
                  (T_0+T_0^\dagger).
\]

Using `exp(±k gamma_0)=cosh k I±sinh k gamma_0` and
`1+m-e^k+sinh k+cosh k=1+m` gives exactly both lines of the
signed note's equation (2). All spatial Wilson terms remain.
The Dirichlet shift obeys the exact identity

\[
I-\frac{T_0+T_0^\dagger}{2}
=\frac12(T_0-I)^\dagger(T_0-I)
 +\frac12(I-T_0^\dagger T_0).
\]

The last term is positive and generally nonzero. Its positive
spin-matrix weight commutes with the temporal shift. It therefore
must remain in the quadratic identity (5), as it does in the note.

The factors in the inverse bounds follow from

\[
\sup_{r\ge0}\left[
r\,\|e^{\pm kx_0}D_We^{\mp kx_0}\lambda\|
 -(1+m-e^k)r^2\right]
=\frac{\|e^{\pm kx_0}D_We^{\mp kx_0}\lambda\|^2}
        {4(1+m-e^k)}.
\]

Here `r` is only the scalar variable in this displayed elementary
maximum, not a physical field or a transfer state. The hypotheses
`0<k<log(1+m)` make the denominator positive. Together with
`(I∓gamma_0)^2=2(I∓gamma_0)`, this verifies the exact coefficient
`[2(1+m-e^k)sinh k]^{-1/2}` in (8), and the spatial coefficient
`[2(1+m-e^k)]^{-1}` in (9). At the admitted positive mass the
spin-square coefficient is exactly `5185/26884224`.

On the circle I checked the two original seam coefficients directly:
the forward difference is
`e^{∓k}(e^{±kN}-1)` and the backward difference is
`e^{±k}(e^{∓kN}-1)`, each with its original Wilson spin factor,
one-half and antiperiodic sign. Thus the Dirichlet coercivity is not
misidentified as a global circular estimate. Both exterior arcs and
both face couplings are explicitly still required in reconstruction.

## 2. Full clover-row commutator and orientation

Expanding the two products in equation (14) gives the transported
curvature differences and the Clifford commutator with exactly the
displayed relative signs. The full Clifford identity is

\[
[\gamma_\mu,\gamma(F^j)]
=2\sum_\nu\gamma_\nu F_{\mu\nu}^j.
\]

It is not a scalar curvature derivative. The exact matrix checker
confirms that removing either complete term fails for its rational
noncommuting original links. The four source outputs remain open.

Both electric–magnetic identities (16) follow by anticommuting each
electric blade with `gamma_0` and commuting each magnetic blade
with it. The second identity, and therefore the penalty
`I+gamma_0`, is the one paired with the original folded `r>s`
orientation. The opposite orientation has the opposite signs.
The note does not impose either ideal spin condition on a generic
physical transition or identify two independent source histories.

I checked the full original current source at the immutable input,
including its Wilson/source contact formula. The note correctly
retains the two electric half-clovers, density derivatives, induced
cubic contacts and both coherent orders in (17). Its proposed
current-normalized residual (18) is explicitly unproved. An
absolute inverse estimate has not been promoted to a relative
long-current estimate.

## 3. Exact Ward witness on the original torus

I checked the complete original source formulas at the pinned
`current_and_ward.md`, especially equations (7)–(10) and (18)–(21).
For the alternating direction-one link family, the ordered `01`
leaves are inverse, direct, direct, inverse squares. Their full
clover cancels exactly. The other five clovers are identically
zero, and periodicity is exact for every even admitted period.

Differentiating the two temporal action plaquettes touching a
direction-one link gives the full value

\[
X_{(x,1),3}S_W
=4(-1)^{x_0}\sin(g_N^2/N^4).
\]

The four spatial plaquette derivatives vanish. The complete
direction-zero derivatives cancel between the opposite spatial
neighbors. The original endpoint average, including its inverse
adjoint transport, therefore gives the negative force
`E_1^3=-4(-1)^x0 sin(g_N^2/N^4)`. The sign of the linear term in
the complete `B_0` is consequently positive as displayed in the
note's equation (8).

The product, Bianchi, mass-current and clover-times-Wilson terms
all vanish on this field because the full clover vanishes at every
site. The entire point-split cubic polynomial remains. Its degree
three cannot cancel the nonzero degree-one coefficient before
integration. This proves the claimed failure of a fieldwise
factorization through even one clover factor. It says nothing
about cancellation after full Berezin and gauge integration.

There are exactly `N^4` nonidentity action plaquettes, with the
trace in the note. The complete action and operator-norm bounds
are therefore exactly

\[
\frac{S_W}{g_N^2}\le\frac{2}{N^4\log N},
\qquad
\|U_p-I_2\|\le\frac1{N^4\log N}.
\]

Thus the counterexample is not excluded by making a fixed
plaquette threshold small. The note correctly avoids assigning
positive probability to this specific family or using it to
infer a physical integrated sign.

## 4. Endpoint scope and sufficient-test limitation

I separately reviewed the new arithmetic and implication in
`residual/actual_endpoint_margin_scope.md`. The two magnetic
budgets are equal at `log N=8`. Its rational exponential series
and geometric tail prove `2980<e^8<2981`, so the first strict
improvement among admitted multiples of three is exactly `2982`.
The cap denominator is `64775`; the fixed positive endpoint
denominator is `64825`. The numerators `9704448` and the frequency
constant `5185/13442112` are correct.

Expanding the full determinant-column square gives

\[
\begin{aligned}
&G_+\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^cc_1+\frac{2c_1^2c_2}{t}\right]-W^2\\
&=c_1^2\left[G_+^2+\frac{2c_2G_+}{t}
                    -(\partial_0^cc_1)^2\right]\ge0.
\end{aligned}
\]

Since `W>0` and `G_+>0`, the first bracket is strictly positive.
This justifies the strict substitution of the improved magnetic
upper bound. I read the immutable PR #207 frequency theorem at
`2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`; its complete summed
current and neighboring-time consequences give the imported
limits in the endpoint note. No original spinor contribution is
discarded when applying those limits to the whole current.

The resulting exponential rate of `G_+` is strictly negative,
whereas the logarithm of `9704448/(64825 N log N)` divided by `N`
tends to zero. Thus `G_+` divided by that explicit budget tends to
zero. Combining this with the displayed Gram identity proves
equation (10) of the endpoint note in its stated direction.

This is a failure of the sufficient criterion with that absolute
budget substituted. It neither proves a zero nor proves a sign
for the actual determinant; it does not refute the criterion with
the actual magnetic norm. It also does not exclude a different
mass sequence. These distinctions are stated correctly.

## 5. Read-only exact replays and hash binding

The following commands were run successfully from the repository
root during this distinct review:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_tilted_coercivity.py
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_ward_clover_cancellation.py
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/residual/verify_actual_margin_scope.py
```

They passed `4`, `2`, and `2` primary finite groups, respectively.
The first retains a complete `192` by `192` Wilson matrix and all
four spinor outputs. The second checks the original `N=36` torus,
all six clovers, all original force directions and colors, and
`329` nonzero cubic monomials in each of the four output rows at
each checked time representative. No physical Haar integral or
actual signed margin is computed by these checks. Reviewer replays
are not additional primary groups.

The exact reviewed SHA-256 values are:

| File | SHA-256 |
|---|---|
| `signed/complete_tilted_coercivity_and_clover_contacts.md` | `d5e9621aaa6ec4c3d7976bac934b33ac54d199c965131e0a0a33426748892593` |
| `signed/verify_complete_tilted_coercivity.py` | `fc5f3c5e34d63348fab187cbc5f7a12fc57db3a3d9fd9561a5f7f4621a9b93a2` |
| `signed/complete_ward_clover_cancellation_test.md` | `347e7167da12a8406a0ac6d400400dad10cd97a080428e706a5bb50abedf2df6` |
| `signed/verify_complete_ward_clover_cancellation.py` | `a20730cdbfbea27d6c0c3ead5e8da01abc5455d6ef9a21e396ae0945c4f33f77` |
| `residual/actual_endpoint_margin_scope.md` | `b989b909019efbd41181545b434f5d08f877f439de1de65690e08ffe1359bfa7` |
| `residual/verify_actual_margin_scope.py` | `c3b685affb398b4e0e2877c341773590b3b4e89c3afe48573fd9e7958a061eec` |

The full source theorem read for this review is Git blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5` at the active input.
The imported positive-endpoint frequency theorem is Git blob
`0e6c01af56ea637713bdfce288f4a05deabc1744` at the stated PR #207 pin.
Those imported analytic results are explicit dependencies; this
review does not present the finite scripts as proofs of their
all-cutoff interacting assertions.
