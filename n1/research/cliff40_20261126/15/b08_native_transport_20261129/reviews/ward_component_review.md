# Independent review of the full-density first-derivative reduction

29 November 2026, UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/native_acceptance`. The reviewer did not author
the scientific result or its verifier. This review covers the frozen
ward component identified in `ward_component_review.json`, from PR 210
commit `3d430b5561cab427eca7bbcd63b22c6b84837241`.

**Decision: accept the exact reduction at its stated scope. No signed
relative bound or scored leaf is proved by this component.**

## Mathematical audit

The input is the actual native kernel of
`b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md`,
equation (8). Its long-curvature coefficient is positive one half;
its adjacent-curvature subtraction has the same factor times
`I_2(beta)/I_1(beta)`. The incoming long product is `U_b^(-1)V_b`.
It must not be replaced by the outgoing order `V_e U_e^(-1)`.
The reviewed proof retains those coefficients and both orientations.

I independently checked the complete fundamental-generator contraction,
the Casimir factor `-3/4`, and the two cross-derivative identities in
the reviewed equations (4)--(6). Differentiating an inverse link gives
the required minus sign. The outgoing cross product contains
`V_e U_e^(-1)`; the incoming one contains `U_b^(-1)V_b`.
The argument is an exact matrix calculation, without a local-field
expansion or a restriction of the original color sums.

The two scalar identities in equation (2) follow, respectively, by
integrating the displayed total derivative in the auxiliary integration
variable and by differentiating its entire integrand. The removable
values are exactly `1/3` and `beta/4`. The integral representations
remain defined at zero trace sum and at antipodal endpoint links.
They do not vary the physical coupling in either the source or the
thermal transfers.

After these identities, compact Haar integration by parts gives the
positive factor four in equation (7). The full native prefactor then
gives the first-density-derivative coefficient
`-2 I_2(beta)/I_1(beta)` in equation (8). The sign agrees with the
skew Haar derivative, and the derivative acts on the entire
`v F_m^can[lambda]`. Applying the divergence theorem entry by entry
to this finite Fock matrix is valid at fixed outer links.
Neither endpoint density nor any noncommuting source matrix moves
through another factor.

The exact source-transfer theorem, blob
`75324f1cb1179284b54652d2eb2dc8f16e2087a5`, equation (4), supplies a
coherent outer product independent of the differentiated gauge link.
Its canonical rescaling is also independent of that link at fixed mass.
Thus the two rows in reviewed equation (10) differentiate precisely
`c^j F_m^can` and `F_m^can c^(j dagger)` in their original orders.
This argument uses the full uncentered source map; it does not discard
a derivative of a half-conjugated source frame.

Equation (9) retains the complete spatial gauge force, with coefficient
`-beta`, and the full canonical fermion-density derivative. No nominal
inverse-beta factor proves smallness: the force contains beta, and the
scalar coefficient functions grow on negative trace sums. At antipodal
endpoints the retained source-gradient term is not zero in general.
The proof correctly states these limitations.

## Original pairing and acceptance boundary

The equality holds before insertion of either thermal arc. Hence it
preserves the original powers `(t-2)/2` and `(N-t-2)/2`, the endpoint
density factors, both coherent orders, and the complete opposite
electric-plus-magnetic current. Its normalization remains exactly

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}
T^{(N-t-2)/2}\right\|_2^2.
\]

All interference terms remain in this norm and in the signed pairing.
The proof does not use probability inequalities for the current-weighted
functional, identify this kernel with the separate Haar insertion at
`-6`, or infer pointwise control at `beta_N=4 log N` from an average.

The missing estimate is still the signed comparison of the whole
scalar-plus-full-density-response pairing with this actual denominator.
No original numerator sign, regular tuned mass, or admissible residual
sequence follows. The original alternative residual route remains
available under the unchanged B08.3 criteria; this review adds no
requirement that endpoint signs be the only permitted method.

## Independent verification

I read the complete verifier and replayed its four exact check groups
under `python3 -I -B`. All passed. During replay, the single receipt
write was intercepted: the generated text was compared byte for byte
with the frozen author receipt, and no author file was written.

The groups cover the unrestricted matrix contraction and both bond
derivatives; scalar coefficient identities and removable values;
noncommuting source-order/divergence signs; and the full spatial-force
product rule with the original arc arithmetic. Their scope is exact
algebraic verification. Arbitrary-volume validity comes from the written
compact-group and finite-source argument. These checks do not execute
the interacting compact integral or prove a missing uniform estimate.
The independent replay adds zero new primary check groups.

**Score consequence of this component: `+0`.** B08.3.3, B08.3.4 and
B08.3.5 are not completed; the already credited supplier is not counted
again. The reviewed score remains `1011/25 = 40.44`, with requested gap
`1/25` to `40.48`. The ledger, rubric and assessments were not changed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/native_acceptance`.
