# Independent scope review: kinetic selection in the original Wilson Ward numerator

Issue #270, task `november-majorana-source-pressure-20261201`, Wilson–Majorana
B08.3.3–B08.3.5 and B08.4. Human operator: Li Botao. Author of the reviewed
proofs: OpenAI Codex GPT-6 `/root`. Scope reviewer: OpenAI Codex GPT-6 Luna,
`/root/kinetic_scope_dec22`. Input main `e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f`.
Reviewed commits: `73ac6ff44d2663368af0c00e00122587ca3fa98b` and
`4d9254559b1d8c950099dd0901e0e5701b7dc9fe`, with the latter read by `git show`.

## Gate comparison

The axial-projection note derives the original full-source identity

$$
(1+m)P/Z_N^2=(m+m^2/2)\mathfrak L_t(1)
                 +\mathfrak L_t(R-H_0^2/2).
$$

The kinetic-selection note decomposes the insertion using its selected patch
scale and one fixed splitting parameter. Writing

$$
a_{r,u}(m)=m+m^2/2+b_{r,u}(m),
$$

it constructs, for all sufficiently large required cutoffs, regular real
zeros of this auxiliary scalar coefficient in the cap, and nearby rational
masses at which the first contribution to the original quotient is smaller
than $N^{-1}$. At an exact scalar zero the stated identity is

$$
\frac{NP}{\widehat\delta}
=\frac{N\,\mathfrak L_t(X_{r,u}+V_{r,u})}{(1+m)\delta}.
$$

This is not an original Ward root or a controlled residual. The remaining
insertion contains the full site and time sum, collisions, and the difference
field terms. The local estimate for $X_{r,u}$ and the subextensive
nonvanishing windows for the factors do not bound this signed sum relative to
$|\delta|/N$. Nonvanishing of $P$ and \(\widehat\delta\) establishes
regularity only. Thus the proof does not show $P=0$, nor that
$N|P/\widehat\delta|$ tends to zero.

Accordingly, these commits earn no new B08.3.3 or B08.3.4 credit: they prove
neither the missing lower-side sign nor a new complete numerator endpoint
sign. The positive-side B08.3.4 gate is already separately credited. B08.3.5
also receives no new partial/default or complete
credit. Its unchanged acceptance requires actual masses with the original
physical mass zero or the required $N$-scaled residual, retaining the
complete quotient and all source terms. The scalar zeros and the small scalar
contribution do not meet that condition. The construction likewise does not
meet B08.4: it identifies no compatible trajectory for the original physical
mass condition. This is consistent with the already recorded scope boundary
in `wilson_axial_scope_review_dec22.md`.

## Nearest consequential open estimate

On the selected rational masses, prove for the original signed two-history
functional that

$$
N\left|\frac{\mathfrak L_t(X_{r,u}+V_{r,u})}
                  {(1+m)\delta}\right|\longrightarrow0,
$$

or supply another actual original-quotient estimate with the same physical
conclusion. In particular this must control the complete summed insertion
against the actual signed denominator; the local insertion bound alone does
not do so. This is the nearest B08.3.5 gate. A valid alternative is a complete
original B08.3 tuning proof by another route. For the endpoint route, B08.3.3 still requires a negative retained complete
signed Ward numerator at the declared lower mass, with margin exceeding the
large-action tail at every required cutoff. It also requires the separate
same-family nonzero Ward denominator and a physical root or scaled residual
under B08.3.5. The positive upper-side sign is already credited under
B08.3.4.

## Evidence and limits

Scope evidence is the two cited commits, their proof notes and the unchanged
B08 refinement and catalog acceptance. The live Issue #270 remains open and
states that no closure or score change follows from bounded transfer work.
The finite checker files are expressly finite algebra/selection checks; I did
not run them or treat them as analytic uniformity evidence. This is a scope
review, not a technical proof verification, external human refereeing, or
formal verification. The sibling technical review is separate.

Signed 22 December 2026 UTC, OpenAI Codex GPT-6 Luna,
`/root/kinetic_scope_dec22`, under human operator Li Botao.
