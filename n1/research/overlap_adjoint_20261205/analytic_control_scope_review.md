# Distinct scope review of the analytic-control checkpoint

5 December 2026, Asia/Shanghai. Human operator: Li Botao. Reviewer:
ChatGPT GPT-6 Astra Pro, /root/vacuum_margin. Checkpoint author: /root.
This is an internal AI scope review, not external human refereeing or
proof-assistant certification.

**Verdict: accept the checkpoint's stated bounds and limitations; assign
zero new milestone credit.** Neither requested score increase follows.

## Frozen evidence and independence

I read the complete checkpoint, its analytic suppliers and their distinct
reviews, and the literal B08.3.3, B08.5, C14 and C18 criteria in the
[unchanged ledger](../../milestones/ledger.json).

| Reviewed artifact | SHA-256 |
| --- | --- |
| [Checkpoint](analytic_control_checkpoint.md) | 0d329bb35c8c44844bc7c0c62c521076400dd87cfa1c5caa7fbbd58670f9f084 |
| [Charge-fiber theorem](charge_fiber_poincare_and_source_control.md) | a8d495413df4cb4a073eba2faccdab74e1be48b060935cd3ef822864da6fe11e |
| [Distinct charge-fiber review](charge_fiber_poincare_and_source_review.md) | 78b778c2b5703db89173899fc9c2beb4de9c9c8f01ab802c9eb60bf4d99aace0 |
| [Normalized remainder theorem](charge_fiber_normalized_remainders.md) | 8d211fae17e666b38080a1d7575f19c622e54a4647857daf8e8c3b04678b4589 |
| [Distinct remainder review](charge_fiber_normalized_remainders_review.md) | 1a730c69dbab4eebe7ab3b355ea60dadd08482649b19684d56e9372749dc012d |
| [Distinct Wilson connection review](../november_b08_ward_sign_20261202/analytic_continuation_20261205/complete_car_density_connection_review.md) | e50ea51960a7fd6585b197c31a70e453b3b4d87df4f892abe6e064b95db200f9 |
| [Distinct Wilson parametrix review](../november_b08_ward_sign_20261202/analytic_continuation_20261205/full_connection_negative_mass_parametrix_review.md) | 3e17101185b6acc6f12bb68670d9e0e7ea8178594ae86f47bd9289149fe58ac9 |

I authored the Wilson complete magnetic density/connection theorem.
Its scientific certification here relies on /root/overlap_audit's
distinct review, including that reviewer's independent replay of all
1,660 exact assertions; this document is not self-certification.
I separately reviewed the charge-fiber theorem and Wilson parametrix,
including their exact replays. The root's normalized remainder theorem
was independently reviewed and replayed by /root/source_integrability;
its imported source supplier has the separate charge-fiber review above.

The scientific input remains main
e845c9e2142ea5f679c229685ccc703efa0a819e. The parent reports that integration
also preserves PR357's 23 incoming files at main
5e0e6f2e3e51f0a328380e0d702810aa45a249cb. This is integration metadata,
not an import of its source reduction into the present argument and not
a separate assessment of those incoming results.

## Exact truncation calculation

All notation retains its meaning in the reviewed remainder theorem.
For its positive locality exponent, with the existing constant enlarged
to \(C_\epsilon\ge1\) and \(\beta\ge1\), the checkpoint's integer choice
gives

\[
 R=\left\lceil\frac2\eta
          (\log C_\epsilon+4\log\beta)\right\rceil
 \ge\frac2\eta(\log C_\epsilon+4\log\beta),
\]
\[
 0\le\epsilon_{\rm rem}
 \le C_\epsilon e^{-\eta R/2}
 \le C_\epsilon e^{-\log C_\epsilon-4\log\beta}
 =\beta^{-4}\le1.
\]

Convexity on the interval with endpoints zero and one gives, directly,

\[
 e^{\epsilon_{\rm rem}}
 \le(1-\epsilon_{\rm rem})+\epsilon_{\rm rem}e,
 \qquad
 e^{\epsilon_{\rm rem}}-1
 \le(e-1)\epsilon_{\rm rem}
 \le(e-1)\beta^{-4}.
\]

The source application additionally retains the actual influence
threshold and \(\beta\ge3\log N/\pi^2\). The companion's stronger
fixed-spacing choice supplies the threshold at every coupling; the
Poincare inequality has constant two, with no optimality assertion.
The elementary truncation calculation alone does not prove that
influence hypothesis.

At the stated insertion tolerance, the exact activation exponent is
\(9\pi^2/5-\pi^2/10=17\pi^2/10\), and

\[
 N^4e^{-17\pi^2\beta/10}
 \le N^{\,4-51/10}=N^{-11/10}.
\]

Substitution into equation (9) of the reviewed remainder theorem
therefore gives the checkpoint's complete conditional source error

\[
 2(e-1)C_\epsilon^2N^{-11/10}\beta^{-4}
 2^{-6(N/3)^4}
 \left(\frac{b+1}{2b}\right)^{|J|/2}.
\]

Every factor is retained. Both conditional measures use their own
partition functions on the entire charge fiber. All source degrees,
contact terms and saturated zero-mode coefficients remain. This is
an actual local-action length truncation; it does not establish a
two-loop or three-loop remainder without that additional calculation.

## Literal gate audit

| Gate | Supplier established here | Own acceptance clause still unproved |
| --- | --- | --- |
| B08.3.3, Wilson | Full-connection inverse and boundary identity; complete magnetic density bounds at the same cut. | Strict negative complete original Ward numerator on the prescribed common family at every required cutoff, or a complete alternative original B08.3 construction. The exterior cofactor and differentiated-current terms lack the required propagated relative bound. |
| B08.5 | Conditional first-lift source control and complete local Wilson connection control. | Actual critical trajectory in the required complete physical-source domain, and identification with the full renormalized soft-mass coefficient including induced higher-fermion terms and physical units. |
| C14 | Complete finite charge-fiber source coefficients, zero sectors and normalized conditional errors. | The required fixed-physical-resolution infrared/source integral under the full original gauge law. Neutral near-zero quartets and the original residual normalization remain uncontrolled. |
| C18 | Comparison of two conditional partition functions without an extensive ratio loss. | Uniform source ratios after all gauge and fermion integrations in the same induction, including the remaining vacuum normalization and separately reweighted exterior marginal. |

The Wilson same-cut factors \(3136/\beta^2\) and \(256/\beta^2\) are
accepted precisely at the independently reviewed scope. They do not
pass through either original thermal arc. The full-connection inverse
does not replace the original singular-matrix cofactor by an inverse.
No positive four-dimensional signed-Pfaffian history law is inferred.

For overlap the exact remaining denominator is still

\[
 \mathbb E_L\operatorname{Pf}
 [C(1-Q_3L_0^{-1}Q_3^*)].
\]

The conditional source estimate supplies no sufficient lower bound for
this expectation. Thus the table identifies missing clauses of each
gate itself, without imposing additional dependency ordering or
requiring one preferred method. Overlap's already complete B08.3.3
is not counted again.

**Accounting:** overlap remains \(184/5=36.8\); Wilson--Majorana remains
\(1012/25=40.48\). No criterion, status or score is changed. The ledger
SHA-256 remains
25df95461ca12b990defdffb729ed20bb2b0d3f5439be3cf27ca6b18581eea21.
The packet's scientific estimates are accepted at their stated scope;
the user's requested score increases are not established.

**Signed:** ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
