# Separate review of the paired Wilson heat calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, root integration agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `determinant_curvature` agent.
Human operator: Li Botao. 25 November 2026, America/Los_Angeles.
This is a separate internal same-family AI review, not external human
refereeing or machine-checked formal verification.

## Reviewed versions

| File | SHA-256 |
|---|---|
| `paired_wilson_heat.md` | `8f7614afff8936374c5f04dcdd031e28c9f5b54cf40a568f12c0cdc2216509fb` |
| `verify_paired_wilson_heat.py` | `33f3c1913e61ba5c8d9477f954aad199dc6055de350e4ef51a46fc6827bdeb08` |
| `paired_wilson_heat_certificate.json` | `eab388406629244845dd7d04ed8c99448cf36639df3ad70e00efeac78053fbad` |

Input main is `aac65b7e7e20d09d761487254c62fb962c06301c`.
The source action and thermal prescription were compared with
`stage30_20261124/wilson/ward/current_and_ward.md`. The continuum
comparison uses Vassilevich, [hep-th/0306138](https://arxiv.org/pdf/hep-th/0306138),
equations (3.46), (3.49), (3.51), and (4.28), opened during review.

## Independent analytic checks

1. Expanding the full normal square gives the two noncommuting
   commutator terms in equation (3), with their displayed signs. Neither
   may be dropped on a curved compact background. The scalar-axis identity
   uses unitarity alone. The complete multiplicity is
   `4/2 - 1 - 4/4 = 0`; the complex ghost and Majorana weights are essential.
2. Direct expansion verifies the sharp `3/16` remainder and its equality
   case. The relative-log bound is `3 * (3/16) * 8 = 9/2`.
   Its common regularizer does not remove zero modes or give a physical
   compact normalization.
3. The four-dimensional Gaussian integrals give
   `27*pi^6/(32768*t^3)` and the exact scaled limit `9/(64*pi^2)`.
   For the shifted Gaussian grid, retaining the nearest point and integrating
   the remaining values on the intervals toward it proves equation (15),
   including a shift halfway between grid points. Maximizing
   `x^2*exp(-t*x/2)` gives `16/(exp(2)*t^2)`. Thus the improved
   `9*pi^2/(64*exp(2)*t^3)` and the finite-torus physical `a^2` bounds follow.
4. The real-mass interpolation gives both terms in equation (18), with
   their different physical cutoff behavior. It does not bound the
   interacting tuned mass.
5. The temporal cosine coefficient ranges from `-(14+2*m)` to
   `-(2+2*m)`. Contour shifts therefore prove (20), and the periodic
   versus antiperiodic difference retains precisely the odd windings.
   The factors twelve and eight count, respectively, all three colors
   and both charged colors. Differentiating the odd geometric series
   gives the full holonomy Hessian. Substitution
   `rho=a*L0/(28*t)` gives the exponents in (26) and (27) under the
   stated condition `a*L0 <= 28*t`.
6. The complete continuum curvature traces give the table in section 7.
   The common connection coefficient cancels, while the surviving total
   is `-3/4` and its ratio to pure Yang--Mills is `9/11`.
   Converting the classical action and the proper-time interval gives
   `Delta beta = -3*log(L)/pi^2`. This is a normalization check of the
   continuum one-loop coefficient, not a new nonperturbative trajectory.
7. Integrating the paired physical density with `dt/t`, then multiplying
   by the physical coarse cell volume, gives (30)--(32). At ratio three
   the complete sum is `91*pi^2/(1728*exp(2))`; the variable-ratio bound
   is `27*pi^2/(512*exp(2))`. The first shell has no small cutoff ratio.
   This auxiliary spectral partition has not been identified with the
   actual October blocking calendar or its Jacobian.

## Replay and negative controls

I read the verifier and independently ran:

```sh
python3 -I -B n1/research/cliff40_20261126/15/supersymmetry/paired_determinant/verify_paired_wilson_heat.py --check
```

Result: PASS. The replay checked 57 noncommuting word slots, eighteen
independent curvature coefficients, 1,280 complete momentum blocks,
and thirty path-versus-momentum moment comparisons in exact arithmetic.
The first thermal moment difference is `4988928`; its normalized
temporal-holonomy second derivative is `-3248`. Omitted commutators,
wrong field weights, and false all-order winding equality are rejected.
The `4^4` finite replay is in the theorem's explicitly enlarged free
rectangular domain; it is not presented as the original physical `N^4`
prescription. All analytic statements require the written proofs above.

## Decision against unchanged C15

Accepted as a bounded Wilson--Majorana calculation. This packet supplies
a useful paired Gaussian contribution and cutoff-uniform thermal estimates.
It does not supply a curved interacting local norm, full physical source
normalization, output-to-next-input admission, a physical mass trajectory,
or the full supersymmetry algebra. In particular, a full Gaussian trace
calculation does not replace the interacting functional by its body.
All three C15 acceptance conditions remain unclosed. No official score or
milestone status change is justified by this review.

Signed: ChatGPT, GPT-6 Astra Pro, root reviewer, under Li Botao's operation.
