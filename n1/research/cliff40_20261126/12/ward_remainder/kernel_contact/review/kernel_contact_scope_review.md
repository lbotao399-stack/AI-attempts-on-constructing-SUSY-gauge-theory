# Independent bounded-scope review: full W5 odd kernel contact

26 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/cliff_task_audit`. Author: ChatGPT, GPT-6 Astra Pro, coordinating agent. This is a separate internal AI review within the same model family. It is not external human refereeing, a different-model-family review, or formal proof certification.

## Decision and exact scope

**Accept the bounded analytic theorem and its finite verification.** The complete odd contact of the original fixed-forest Majorana kernel has W5 order-zero canonical coefficient-value bounds `(8+168 g^2) sum_x ||xi_x||_1` at retained radius one and `(10+336 g^2) sum_x ||xi_x||_1` at retained radius two. All original source radii, degrees, scalar coefficients and spin/color coordinates are retained. The gauge supremum is taken separately for each coefficient before the coefficient sum.

The underlying map is the original coisometric, increasing-coordinate forest on the cells `3X+{0,1,2}^4`. This result is not transferred to the curved centered all-shortest-path average. The division in the reference conditional operator is by the explicitly normalized coarse contact Gaussian, not by a physical Pfaffian or a signed gauge integral.

## Mathematical checks

1. The conditional mean and covariance agree with the complete reference pushforward. With `QQ^T=I`, the covariance identity is exactly `Q[(I/2-Q^TQ/6)C^(-1)]=(1/3)QC^(-1)`. Translating the full fine field and using left Grassmann derivatives gives the retained coefficient `2/3` and the contraction coefficient `-1/(3 sqrt(3))` in proof equation (6). Testing a degree-one input fixes the contraction sign; a constant input fixes the nonzero retained-mean term. The formula is valid for either input parity with the stated source ordering.

2. The monomial estimate retains the complete covariance Pfaffian before summing contracted subsets. Its covariance norm is at most one half. Each original fine coordinate has three possible output colors; summing their individual compact suprema gives mean cost `h/(3 sqrt(3))`. The resulting price per fine coordinate is `h/(3 sqrt(3))+1/sqrt(2)<h` at both stated radii. This is a direct canonical-coefficient argument; no weaker C10 decomposition estimate is promoted to the W5 norm.

3. Summing every fine Grassmann derivative of a degree-n monomial gives `n` times the price to degree `n-1`. The complete finite geometric sum bounds it by `h^n/[h-h/(3 sqrt(3))-1/sqrt(2)]`. Together with the entry bound `|(QC^(-1))_ij|<=1/9`, this removes the degree factor without losing a coordinate-count or volume factor. All spectator-source factors survive with their original weights.

4. The clover estimate pays all six planes, all three transported output colors, the original averaging factor `1/9`, and all four spinor entries. The full sum of coefficient suprema is bounded by `4 sum_x ||xi_x||_1`. Inserting the exact Wick identity gives the rational shift bounds `22/3<8` and `884/93<10` displayed in equation (12). These inequalities use valid positive rational majorants of the square roots.

5. The imported PR164 single-link kernel derivative bound 16 is explicitly proved there in this stronger coefficient-value norm at both radii. Applying it to the entire odd multiplier times the input, frozen at the real base field, accounts for the cubic contact from varying the average. The forest has 80 edges, indegree at most 1, outdegree at most 4 and maximum endpoint weight 7. Thus `16*(h/2)*3*7=168h` is the correct gauge-contact coefficient. The resulting numbers 168 and 336 include every adjoint generator.

6. The proof keeps the reference-density contact, the later reference-gauge derivative and the normalized forward gauge-kernel derivative as separate physical insertions. It makes no assertion that an individual kernel term is a small physical supersymmetry defect. It also keeps the actual clover support outside the averaging cell when present.

## Independent replay

The reviewer read the complete proof and verifier, checked the pinned source conventions, and ran:

```text
python3 -I -B n1/research/cliff40_20261126/12/ward_remainder/kernel_contact/verify_complete_coefficient_contact.py
```

The checker exited zero. It independently matched all six registered source files, reconstructed the full 12-by-972 coisometry with nonconstant compact adjoint transports, checked its complete covariance and charge identities, retained all 16 Clifford words, enumerated the actual 81-site forest, and verified the exact rational constants and the missing-mean/missing-contraction/sign negative controls. Its exact JSON certificate comparison passed. All five supplied packet files had identical SHA-256 and Git-blob hashes before and after this replay. The script's integer matrix products stay within exact int64 range; no spectral or floating-point acceptance test is used.

The finite checks substantiate the stated algebra and arithmetic. The all-degree norm theorem follows from the written argument, not from a finite list of tested inputs. The companion receipt records the exact replay times, command, author file hashes and log hashes.

## Remaining obligations

No ordered gauge-derivative jet estimate, growing direction-weight estimate, connected-support norm, physical conditional mixing, centered-map generalization, total Ward-defect smallness, or repeated interacting closure follows from this result. An extensive test retains its explicitly displayed extensive test budget. The actual induced-versus-prescribed variation and source/current/thermal comparisons remain separate. C15, the other frozen criteria and all route scores remain unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/cliff_task_audit`.
