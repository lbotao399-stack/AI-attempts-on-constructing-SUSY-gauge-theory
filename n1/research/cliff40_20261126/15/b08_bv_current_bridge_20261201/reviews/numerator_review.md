# Independent review of the complete numerator margin

1 December 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/history_exchange`. This is internal AI review,
not external human refereeing or formal proof-system verification.
I author the separate determinant companion and the earlier tilted
Wilson/clover calculation; those results are not accepted by this
review. I independently derived the proposed numerator decomposition
before reading the final manuscript. The lower-bound strengthening
and the explicit residual cross-term observation are attributed to
`/root/acceptance_audit` in the reviewed note.

**Decision: pass at the stated conditional scope.** The actual original
numerator equals the nonnegative independent-history expression plus
the stated full-spinor remainder. The exact coefficient norm, its
finite thermal bound, and both sufficient sign conditions are correct.
The positive-endpoint input supplies strict positivity of the
reference part eventually. It supplies no comparison with the actual
remainder and therefore no physical endpoint sign or completion credit.

The review binds these SHA-256 values:

| File | SHA-256 |
|---|---|
| `signed/full_spinor_endpoint_margin.md` | `c7c71e7475d8a5d6a229dc34737cd24a541cafec54b51b3b2aa3236315eb6c1a` |
| `signed/verify_full_spinor_endpoint_margin.py` | `5836aa47ad87853dc3054185ef2a18331b14929c79686939625aac925fa8c43d` |
| `signed/full_spinor_endpoint_margin_receipt.json` | `05f2f9f364317520b677d6aedd10770e3649e82fb1ebbdada6d5ff15cb696f11` |

I checked (5) directly against the complete original spectral rows at
input `890995fbbfb84c8b839ad648dcfa45799e28498f`. Substitution of (4)
leaves the full electric column unchanged; the term proportional to
the full current cancels exactly. The product in (6) uses independent
transition histories and independent common momenta. Its sign follows
from the norm bound for the complete Hermitian involution `gamma_0`;
it does not require an eigenvector condition on any generic
common-momentum matrix element.

For (7), subtraction of its right side from the exact positive part
gives the product of `G_+` with the complete difference in (8), plus
`partial_0^c c1` times the corresponding signed gamma-zero difference.
The latter has absolute value at most (8). The resulting lower bound
is precisely `G_+ - |partial_0^c c1|` times (8). The hypothesis is
therefore used and cannot be replaced by strict Wronskian positivity.
I read PR207's `reviews/positive_endpoint_frequency.md` at
`375d6163f41b28920b69e719b300b5aaa38eb3a5`; its full source-plane
derivative statement gives both scalar inequalities in (9) for the
unchanged original current. This implication is eventual at the fixed
positive mass, not uniform over the complete signed cap or a finite
prefix.

I expanded the complete coefficient square in (10), retaining its
signed cross term. The cross term is twice the square of the original
gamma-zero derivative with its negative sign; the remaining scalar
term restores one copy, leaving exactly the coefficient printed in
(10). The inherited extra moment costs at most `2 c2/t`; it does not
cost a shifted-time current. The finite neighboring-time traces and
this bound justify all Cauchy–Schwarz estimates and products. Equal-gap
ordinary current remains in `c2`, and its derivative contribution is
exactly zero. The denominator in (12) is strictly positive under the
stated strict slope hypothesis. The reversed sign condition follows
by the second complete algebraic source identity, with the same
coefficient norm.

I checked (13) independently: the two ordinary electric–magnetic cross
terms cancel, and the real parts of the two gamma-zero cross terms
cancel by Hermiticity. The reverse-arc check in (14) is also correct.
In full matrix form the original charge-conjugation relation gives
\[
\gamma_0(-C\gamma_0)^{-1}
=-(-C\gamma_0)^{-1}\overline{\gamma_0}.
\]
The original coherent-adjoint matrix is unitary. Applying this identity
to the complete conjugated reverse-transition column changes the sign
of `gamma_0` inside the source difference and preserves its full norm.
Thus the folded norm cannot be relabeled as an ordinary same-adjoint
local self-correlator with the same mark on both thermal arcs. The
manuscript retains this limitation explicitly.

Executed from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/verify_full_spinor_endpoint_margin.py
```

All **5 grouped exact checks passed**. A separate read-only replay
compared its entire standard output byte for byte with the frozen
receipt and passed. These replays are not additional scientific
groups. The verifier checks the finite contraction algebra, both
thermal arcs at periods 36, 39, 42 and 45, and the stated auxiliary
negative control. It does not evaluate the physical Haar–Berezin
integral or prove the missing same-mass relative norm.

All original clovers, electric half-marks, coherent orders, density
derivatives, Pfaffian charts and Wilson/cubic contacts remain within
the complete source law. The original and staggered probes, the
two-history gamma-zero mismatch, and the accepted score are unchanged.
The still missing input is exactly the actual full-source inequality
(12), or another sufficient estimate proving an original admissible
mass sequence. No such input is supplied by this review.
