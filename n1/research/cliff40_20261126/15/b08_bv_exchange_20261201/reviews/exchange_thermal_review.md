# Distinct review of the complete thermal Gram remainder

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/history_exchange`.
This is an internal AI analytic review, not external human refereeing
or proof-assistant verification. I authored the separate exchange
calculation in this packet; I did not author the thermal Gram proof
reviewed here. The proof credits `/root/conditional_witness` and the
coordinator's common-momentum refinement explicitly.

**Disposition:** accept the stated analytic inequalities and their
limited scope. They give no signed anchor or completed B08.3 leaf.

## Exact reviewed files

| File | SHA-256 |
|---|---|
| `conditional/complete_thermal_gram_remainder.md` | `76dcdd3f3d718a03b5cfc5f25c40d60e196a14f93d4d1f5666f9c590e36a4dc0` |
| `conditional/verify_thermal_gram_remainder.py` | `25bf9d60936e17a1fbe92483c1208b8e9ef027aeaad7ed4e6988bae6ce9a96dd` |

The inherited scientific input is
`58e42f1cb86ce746158e9692ccaf0b878162cd7d`.
I compared the new formulas with the complete mixed spectral rows
and original electric/magnetic Gram theorem already downloaded at
that revision.

## Independent analytic checks

1. The exact extra squared norm follows directly from
   \(\coth^2(tE/2)-1=1/\sinh^2(tE/2)\). Multiplication by the
   complete derivative weight gives
   \(2(\lambda_r\lambda_s)^{(N-4)/2}\sinh E/\sinh(tE/2)\),
   including the original \(N^3Z_N\) divisor. Dividing by the
   complete ordinary thermal weight gives exactly
   \(2\sinh E/\sinh(tE)\), not a factor missing one thermal arc.
   The full finite geometric sum proves the strict upper bound
   \(2/t\) for both even and odd admitted \(t\), and its limit
   at positive gaps tending to zero proves sharpness of that scalar
   constant. The inherited nonzero derivative current makes the
   integrated upper bound strict.

2. An exactly zero gap is not replaced by the continuous extension
   of the positive-gap expression. It contributes its entire
   undifferentiated current weight to \(c_2\) and zero to the
   derivative Gram. The proof states this distinction explicitly.
   The estimate therefore proves finiteness without assuming a
   positive minimum gap.

3. The three columns are the full current, its entire gamma-zero
   transform multiplied by the stated thermal ratio, and the full
   electric source. Their real Gram entries are respectively
   \(G_+\), \(\partial_0^cc_1\), \(A+C\), \(\tau_2\), and
   \(A\). The mixed gamma-zero entry is the full contraction
   \(\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
   \gamma_0\langle r|T_{\chi^E}|s\rangle]\). Consequently the
   proof remains valid in every generic common-momentum block.
   It does not assume a parity label there or replace this mixed
   contraction by the product of two scalar ratios. Thus the
   same-transition covariance retained in the original spectral
   packet remains present.

4. Raising only the middle diagonal by its proved positive
   remainder preserves positivity of the entire real quadratic
   form. Expanding its three-by-three determinant and multiplying
   by \(G_+\) gives exactly the product of the two stated Gram
   deficits minus \((P/Z_N^2)^2\). The second deficit is
   \(A[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]-C^2\).
   This proves the signed-numerator magnitude estimate with its
   stated coefficient. No spatial sector or spinor eigenspace is
   removed. In particular an electric matrix element at zero
   full current remains in \(A\) and in the second deficit.

5. The electric-row identity is
   \(A+C=G_++\partial_0^c\operatorname{Re}
   \langle\chi,\chi^B\rangle_t\). Complete
   Cauchy–Schwarz and the inherited magnetic budget yield precisely
   \(A+C>G_+-\sqrt{156G_+/[25(1+m)t]}\). At the original mass
   cap the coefficient is
   \(156\cdot3\cdot2592/(25\cdot2591)=1213056/64775\).
   Completing the square recovers the earlier negative constant
   after minimization; retaining \(G_+\) is an actual strengthening
   of that particular bound. It does not establish the unproved
   condition \(G_+\ge156/[25(1+m)t]\).

The review uses the exact original physical current normalization.
Products of integrated entries preserve independent histories;
there is no identification of their common momenta. The original
and staggered Fourier probes remain distinct. The proof makes no
claim to evaluate their signed responses or to cancel the retained
two-history squared-gap mismatch.

## Executed check and scope

I independently ran, from the sparse input repository root,

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/conditional/verify_thermal_gram_remainder.py --check
```

It passed the three reported groups: polynomial Gram expansion;
both thermal orientations at \(N=36,39,42,45\); and complete
four-spinor Gram fixtures at \(N=36,39\). The fixtures retain
both gamma-zero signs, ordinary zero-gap current weight, and an
electric-only contribution. They are auxiliary algebra checks and
do not specify an interacting physical spectrum or evaluate a
continuous Haar integral. The uniform scalar inequality is supplied
by the written finite geometric-sum proof.

The complete upper bound still needs the actual current and
electric/magnetic Gram values. A symmetric magnitude bound does
not orient an endpoint. Neither determinant exclusion on the
numerator-zero set nor an admissible sequence with
\(N|P/\widehat\delta|\to0\) follows. The accepted value remains
\(1011/25=40.44\), with no criterion, ledger or workstream change.
