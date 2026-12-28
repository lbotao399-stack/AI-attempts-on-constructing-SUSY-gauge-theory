# Independent AI review: quantitative N=432 negative neighborhood

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
Human operator: Guo Shaoyang. Review type: distinct-agent internal AI mathematical
review, not external human refereeing or formal verification. The reviewer did
not author the neighborhood proof or its verifier. Review input main:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## Decision

Accept the stated finite-regulator result: an explicit interval inside the
original allowed negative bare-mass window has a strictly positive lower bound
on the negative-sector integral and on its actual absolute-Pfaffian probability.
The bound includes the Pfaffian amplitude, full product Haar volume, and original
interacting Wilson gauge weight. It is not an upper bound, a useful lower average
sign, a tuned-root identification, or a thermodynamic statement. No C14 completion
or score change follows.

## Files actually reviewed

| File | SHA-256 |
|---|---|
| `negative_neighborhood.md` | `4c0967a18b2290a840a28fe3b922e4ecb40ec34b3f7ced8de11e92c193a8dfb8` |
| `verify_negative_neighborhood.py` | `926f7ad31183659e3023ec7b8b3db5479b8a50eacc33b71e9c161de348190b55` |
| `negative_neighborhood_results.json` | `e14f80cb9e4110163fd82c91a94c35162338155512d25a87b897352ee516fa5c` |

The verifier pins the inherited exact sign program by SHA-256
`6ac80f284c6ebdc19900d61b69e21ca700dffe27dc99be41c41db49730255119`.

## Mathematical checks

1. The two exact shifted inertias of each retained Hermitian symbol are equal,
   and both shifts are nonsingular. This gives a strict rational-symbol gap
   above `10^(-13)`. The displayed Fourier error is below `12*10^(-24)`.
   The new program also checks every discarded symbol within the original index
   box and the uniform outside-box margin; they exceed `10^(-13)`. The omitted
   opposite momenta have the same singular spectrum by the original charge
   relation. Multiplication by the original unitary chirality matrix preserves
   singular values. Therefore the claimed full-operator lower gap is justified.
2. The adjoint operator norm changes by at most twice the fundamental SU(2)
   operator norm: subtract the two conjugations of a traceless Hermitian Pauli
   matrix. The two Wilson spin projectors are orthogonal. Each directional
   combined shift therefore costs `2 epsilon`, and four directions cost
   `8 epsilon`, including the same seam signs. Adding the mass displacement gives
   exactly `gamma/2`. The connected product of group balls and mass interval
   preserves the real negative orientation and the gap.
3. With `12V` singular values, a gap `gamma/2` implies Pfaffian modulus at least
   `(gamma/2)^(6V)`. There is no removal of exceptional fields elsewhere.
4. For SU(2), the plaquette action is one half the squared operator distance
   from identity. Four-link telescoping and `6V` plaquettes give exactly the
   exponent `3 beta V (eta+4 epsilon)^2`. The normalized one-link class density
   is `2 sin(theta)^2/pi`; integration over `0<=theta<=epsilon` gives more than
   `epsilon^3/12`, using `epsilon<1<pi/2` and `pi^3<32`. The product contains
   all `4V` original fundamental links. Gauge redundancy makes this lower bound
   conservative and does not invalidate the product Haar calculation.
5. `D_{-t}=(4-t)I-sum V_mu`, with each `V_mu` unitary, gives the all-field norm
   `8-t` for the stated interval. Since the Wilson action is nonnegative,
   `Z_abs<=(8-t)^(6V)`. The uniform denominator replacement uses `t_min`
   in the correct direction. The inherited positive thermal trace for `m>-1`
   justifies the identity with total variation and ensures the actual negative
   probability is below one half. The explicit lower expression is itself
   strictly below one half.

## Independently executed command and result

Executed on the already authorized Mac via RDC, using standard-library Python:

```sh
python3 -I -B /tmp/shaoyang-susy-pro-20261201-p05/n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/verify_negative_neighborhood.py
```

Exit code 0; observed runtime 4.85 seconds. The replay passed the inherited 34
exact inertia checks, 7,952 discarded inside-box margins, and the exterior margin.
The smallest discarded inside-box margin has the rational lower floor
`1690602699533/500000000000000000`; the outside margin has floor
`63030834345039/250000000000000000`. Both comfortably exceed `10^(-13)`.
All new exact constants, mass-window containment, Haar factors and powers pass.
The output agrees with the recorded JSON. Its decimal logarithms are labeled
size illustrations and are not used as exact probability certificates.

The result is specifically a quantified strict finite negative-sector statement.
It provides no finite-to-infinite-volume extrapolation, independence of copies,
negative-sector upper bound, or evidence that total variation diverges. The
original zero/saturation sectors remain part of the full integral. No unresolved
mathematical objection to this bounded statement was found.
