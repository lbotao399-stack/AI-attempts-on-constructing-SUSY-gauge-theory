# Distinct review of the actual signed-current functional

29 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/connected_acceptance`.
This reviewer did not author the entropy proof, its verifier or its
explicit fields. This is a separately tasked internal AI review, not
external human refereeing or formal proof verification.

Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.
Reviewed proof: `entropy/actual_signed_current_functional.md`, SHA-256
`979da21a54b5d880ae4c20097040cb2f0849e96d52b4b0c6f0d065e75ff40a5d`.
Reviewed verifier: `entropy/verify_actual_signed_current_functional.py`,
SHA-256 `9d6d499aef21b3aa8be0f3f7b4c3a1a105d41c2283022d03d7b1eb8f4288d90b`.
Reviewed receipt: `entropy/actual_signed_current_functional_checks.json`,
SHA-256 `1fe5efcc40eafdc6a79b5d94304a452b16e0056523a4847bb594f11a6a8e9cf7`.

**Decision: accept the stated sign-changing conditional-current and
negative connected-variance theorem, with zero scoring increment.**
The theorem is about the actual complete signed source at the original
thermal cut. Its smooth multiplier is not the Wilson action score or
the ordered electric Ward remainder. No estimate for either of those
particular insertions follows from this decision.

## 1. Source and Majorana checks

I independently read the original current and condition, and the
nonnegative-mass Pfaffian proof. Computing Git blob hashes of the local
source bytes gives exactly:

| Source | Git blob |
|---|---|
| `current_and_ward.md` in the ordered-current physical inputs | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| `original_condition.md` in those inputs | `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba` |
| `n1/research/stage35_20261124/currents/positive_mass_contact.md` | `80ff6b6517f5e697022eba4751a2b6769a8e8566` |

The conditional Gaussian uses the original covariance
`D_W(0;U)^(-1) C^(-1)` and the original order of the two odd currents.
The four-spinor trace, not a single spinor entry, is used. The identities
in `positive_mass_contact.md`, equations (3)--(4), preserve the full
quadratic form and have determinant one. The complete current rows
transform by the same spinor conjugation, because every clover color
coefficient and every adjoint shift is real. They make the conditional
readout real wherever the inverse exists. The same congruence, or its
continuous Pfaffian-minor extension, proves reality of the unnormalized
readout at singular fields as well.

Equation (6) of that source proves a nonnegative oriented Pfaffian at
mass zero on the entire compact gauge space. On each nonsingular
neighborhood in the new proof it is strictly positive. No absolute
Pfaffian or chosen determinant square root is substituted.

## 2. Explicit fields and complete inverse

All links of both fields are specified. Their source-time plateaus
contain the times `-1,0,1` and `t-1,t,t+1` separately. Thus every
temporal clover leaf at either source is exactly the identity. The
four oriented magnetic leaves are all included. Their first and second
color coefficients cancel only in the full clover sum, while the third
coefficient is exactly

\[
\frac{16384N^4}{(4096N^4+1)^2}.
\]

Changing the sign of the second-direction link on the second plateau
reverses this coefficient and retains its magnitude. This is an
evaluation of the complete current on two original fields, not a
modification of the physical source family.

The lower free singular-value estimate uses every momentum:

\[
\left[\sum_{\mu=0}^3(1-\cos p_\mu)\right]^2
+\sum_{\mu=0}^3\sin^2p_\mu
=2\sum_{\mu=0}^3(1-\cos p_\mu)
+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)
\ge\frac4{N^2}.
\]

The spatial character sum in the observable selects its exact spatial
sum of the full inverse. Spatial homogeneity permits evaluation of
that block; it does not replace the full determinant or discard modes
from the inverse perturbation estimate. The full temporal shift obeys
`T_0^N=-I`. Both original antiperiodic image contributions give

\[
-\frac{I-\gamma_0}{4}+\frac{I+\gamma_0}{4}
=\frac{\gamma_0}{2}.
\]

The adjoint link distance and both hopping orders in both nontrivial
directions imply the complete Wilson perturbation bound

\[
\|D_W(0;U)-D_W(0;I)\|
\le\frac8{\sqrt{4096N^4+1}}<\frac1{8N^2}.
\]

The exact inverse identity therefore gives

\[
\|D_W(0;U)^{-1}-D_W(0;I)^{-1}\|
\le\frac{1/(8N^2)}{(2/N)(2/N-1/(8N^2))}
=\frac1{32-2/N}\le\frac{18}{575}.
\]

The Clifford relations in the proof reduce the conditional readout
to `tr(gamma_0 times the full third-color inverse block)`, with the
explicit relative sign of the two magnetic rows. The free readout is
exactly two; the four-spinor trace error is at most `72/575`. This
justifies the two intervals with endpoints `1078/575` and `1222/575`
times the square of the displayed curvature coefficient, for every
period in the stated domain, including odd periods.

## 3. Full-link neighborhoods and interference

The neighborhood is in every original link, not only in the two
homogeneous directions. The radius is exactly

\[
\frac4{(4096N^4+1)^2}
=\frac1{4096N^4}\frac{16384N^4}{(4096N^4+1)^2}.
\]

The factor sixteen in the complete Wilson perturbation bound includes
four directions and two hopping orders, with adjoint distance at most
twice the fundamental distance. The resulting inverse bound is `2N`
and its inverse-difference coefficient is `32N^2`.

Four links per plaquette, two anti-Hermitian terms and four leaves,
together with the original factor one eighth, give curvature-matrix
change at most four link distances. Original generator normalization
doubles this bound for the full color row. Summing all six curvature
planes gives the complete point-current row bound forty-eight times
the link distance. The original full timeslice sum contributes the
factor `N^(3/2)` in operator norm; it is retained even after spatial
homogeneity is lost.

The three product-difference terms, including all four spinor outputs,
have coefficients

\[
4\cdot48N^{5/2},\qquad
4\cdot64N^{7/2},\qquad
4\cdot192N^{5/2}.
\]

The middle term first has the square of the curvature coefficient;
that coefficient lies in `[0,1]`, so the stated enlargement is valid.
Using the radius and `N^(5/2),N^(7/2)<=N^4`, the full error is bounded
by `19/64` times the squared coefficient. The remaining exact margin is

\[
\frac{1078}{575}-\frac{19}{64}
=\frac{58067}{36800}
=\frac32+\frac{2867}{36800}.
\]

These bounds apply to every electric and magnetic row after perturbing
every link. Both interference terms are therefore retained in the
neighborhood assertion. The strict interiors are nonempty full product
Haar-open sets and have positive Haar measure.

## 4. Signed integrated conclusion

The unnormalized current readout is a real gauge-invariant polynomial,
with the full Pfaffian-minor definition at kernel strata. It has both
signs on the open sets just proved. Applying the smooth real function
`exp(-1/s^2)` on `s<0`, extended by zero on `s>=0`, to that readout
produces the nonnegative multiplier used in the proof. Its gauge
invariance follows directly; no gauge averaging is required.

The Wilson weight is strictly positive. The products of the raw
readout with this multiplier and its square are nonpositive everywhere
and strictly negative on a set of positive Haar measure. Division by
the positive actual partition and separated current preserves strict
negativity. Subtracting the square of the first normalized expectation
then proves the stated negative connected variance.

The multiplier can depend on the full gauge field. This is enough to
disprove positivity of the current-inserted gauge functional. It gives
no negative-variance theorem for the particular local Wilson action
score, and no sign or bound for the ordered electric remainder. It also
does not contradict positivity of the complete current's reflected
Hilbert--Schmidt norm, which is a different assertion.

## 5. Independent finite replay and acceptance

I executed the unmodified verifier body using `runpy.run_path` under
Python, with `pathlib.Path.write_text` intercepted solely to compare
the generated receipt to the existing bytes and suppress its write.
The comparison was exact, the process exited zero, and all four groups
passed:

1. Complete four-leaf products and the full adjoint link distance.
2. Complete Clifford, Majorana and four-spinor readout identities.
3. Both antiperiodic images, exact left and right inverse tests at
   periods 36 and 39, and the full four-momentum gap polynomial.
4. Exact inverse, neighborhood and strict sign-margin constants.

This is a replay of four existing groups, not four additional groups.
The analytic proof supplies the arbitrary-period and full-neighborhood
statements. No interacting compact gauge integral was evaluated, no
formal proof kernel was run, and no hosted validation was observed by
this reviewer.

The theorem does not orient the actual physical numerator, choose
regular masses, or prove the required `N`-scaled mass limit. It
completes none of the open B08.3 leaves under the unchanged ledger.
The verdict is acceptance of this bounded obstruction with increment
zero, preserving the reviewed score `1011/25=40.44`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_acceptance`.
