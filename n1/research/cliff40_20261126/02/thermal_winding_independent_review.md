# Independent internal AI review: bare thermal winding estimate

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`determinant_curvature` agent, separately tasked from the coordinating author.
Date: 25 November 2026, America/Los_Angeles. This is a same-model-family
internal AI review, not human refereeing or formal verification.

## Reviewed scope

Accepted at its stated **bare centered Wilson–Majorana determinant** scope:
the exact cancellation of all diagonal normal-square words before a changed
spin direction can wind; the volume-independent local determinant-logarithm
bound; and the first two ordered real-gauge derivative bounds.

I read the full proof and verifier. I separately checked the imported
Poincare/gap proof in W2 at
`72cd7b4a952082f23555239bfa7ea9eef3b4bca4`,
`n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md`,
especially its equations (3), (6), and path lengths. That proof uses
orthogonal, consistently seam-decorated transports, so replacement of one
flat spin-sign system by another preserves its stated hypothesis.

## Analytic checks

1. Accretivity gives the lower singular-value bound \(\gamma\); the full
   operator norm is bounded by \(8+|m|+a\). Therefore the normal-square
   contraction is positive and has the stated cap \(q<1\). No determinant
   phase has been inferred from this fact.
2. A shortest centered path has length at most four, a term of
   \(Q^{\mathsf T}Q\) at most eight, and a normal-square word at most sixteen.
   A diagonal product of \(n\) such words has total lifted length at most
   \(16n\). If that length is below every changed period, its changed winding
   components vanish. Thus the two signs agree term by term, including
   all noncommuting gauge transport and spin matrices. The threshold
   \(p=\lceil N/16\rceil\) is correct, also when \(N\) is a multiple of 16.
3. The Majorana logarithm is one quarter of
   \(\log\det(M^\dagger M)\). The site dimension twelve gives the constant
   \(3\log[(8+|m|+a)^2]\) and the difference prefactor six. The global bound
   is extensive, as the note explicitly states.
4. A derivative can hit any factor of a path. The \(Q^{\mathsf T}Q\)
   coefficients have absolute row and column sums at most one, so the
   length bounds eight and sixty-four give its first and ordered second
   derivative constants. The eight directed Wilson hops give the other
   terms in (9). Differentiating \(M^\dagger M\) produces both mixed
   first-derivative products; their factor two is retained in (11).
5. Differentiating \(T^n\) gives \(n\) second-derivative terms and
   \(n(n-1)\) ordered two-hit terms. The factors \(1/n\) in the logarithm
   give exactly the tails in (12)–(14). The \(p=1\) branch of (14) is
   necessary and correctly stated. Both differentiated series converge
   uniformly under the common compact-field gap.
6. The sign conclusion is explicitly conditional on the inherited real
   Majorana class and a common oriented basis. Increasing the mass keeps
   accretivity and connects each sign system to the common positive-mass
   leading coefficient. Without that reality/orientation input the
   normal-square argument gives only an absolute-value logarithm.

No mathematical correction was required in this review.

## Independent exact replay

Executed from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/02/verify_thermal_winding_bound.py --check
```

The command exited zero and reproduced:

```text
PASS: 1280 complete momentum blocks, 3072 coordinates per sign structure
PASS: exact winding cancellation, all 4 thermal-axis transforms, nonzero order-4 control
PASS: 147 exact tail/constant checks; no floating point
Thermal minus periodic fourth moment = -78048/390625
```

I checked the finite control's exact scalar normal-square symbol:
\((6-\sum_\mu\cos p_\mu)^2+\sum_\mu\sin^2p_\mu
=40-12\sum_\mu\cos p_\mu+2\sum_{\mu<\nu}\cos p_\mu\cos p_\nu\).
This identity acts on the entire four-spinor, three-color space. The
period-four identity-block control is explicitly distinguished from the
ratio-three analytic application. Its additional low-order cancellation
is not used as a general-field hypothesis.

Reviewed SHA-256:

| File | SHA-256 |
|---|---|
| `thermal_winding_bound.md` | `b6bb2695e4130d058c5bbc6bb1bdd84b9d15b0f3c3b0fb3767eb0a095a13d830` |
| `verify_thermal_winding_bound.py` | `83466869b96564b087595dc97bf894d50bfbce25802a5b733c91ccb38dac211b` |
| `thermal_winding_certificate.json` | `4c81d6f2129937692f56fb174c0b2cf32cd0b7546b2cade8c0e11182efe629ff` |

## Acceptance limits

This result pays a bare local spin-sign defect and its first two ordered
gauge derivatives. It neither fixes the separate centered-origin
translation obstruction nor supplies an interacting infinite-range
operator's weighted winding decomposition. It does not establish a
thermal counterterm's vanishing at fixed period, the full physical source
hierarchy, the original October `Rep`, or a complete C15 criterion.
I recommend accepting the bounded theorem while leaving Issue 136 and
the scientific score unchanged.
