# Independent technical review: spatial filter and determinant truncation

Issue #305, task `overlap-adjoint-20261205`. Human operator Li Botao.
Reviewed proof commit **b7057b978cce909f4e886097e0a76bbe2ef35576**
against input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

## Findings

I found no blocking mathematical error in
[`overlap_spatial_filter_dec22.md`](overlap_spatial_filter_dec22.md) or
[`overlap_spatial_expansion_dec22.md`](overlap_spatial_expansion_dec22.md),
conditional on the explicitly cited gauge support, rectangle-moment,
fourth-moment, pressure, and source estimates. The review checked how these
inputs are used here. It does not certify those older proofs independently.

The rational filter has the needed uniform floor. For $|x|<\omega$,
$f(x)\ge1/8$, and for $|x|\ge\omega$ the $x^2$ term gives the floor, so
$x^2+\omega^2 f(x)^2\ge\omega^2/64$. This yields
$|1-xq(x)|\le8f(x)$. The cited full-lattice singular count, with
$u_0^4\le s=\omega^4$, gives at most $CVs$ slots below $\omega$.
On dyadic bands above $\omega$, the contribution to $\operatorname{Tr} f(M)$
is bounded by $CVs\,2^{-2j}$. Thus the asserted $CVs$ trace scale follows.
The product restriction uses positive diagonal entries of the column assembly
of $f$, so each of its three partial traces is bounded by the full trace.
The separation and finite propagation bounds give the stated dependence on
one link set at fixed $W$.

For the polynomial linearization, eliminating the auxiliary chain substitutes
$B^nQ_c$ in slot $n$. Since $A_nB^n=P_nL^{nk}$ in the stated order, the
Schur complement is $M_JQ_c$. The auxiliary triangular determinant is one.
The checker also exercises noncommuting finite matrices for this identity.
The auxiliary weights preserve exponential decay when $\gamma$ is chosen
below the decay constants. The bin-distance inequality
$(\delta-1)r\le\operatorname{dist}(v,u)$ for $\delta\ge2$ gives summable
weighted row and column tails after increasing $C_1$. Fixed signed bin
differences are trace-norm contractions by diagonal unitary averaging.
Together with the product trace bound, these facts support the claimed
$\exp(CVs)$ determinant bound.

The order of the two coefficient tails is necessary and is used correctly:
the $w$ tail is taken at $z=1$, then the $z$ tail among retained $w$ degrees.
At $d\ge\beta^{12}$, the long-entry and auxiliary corrections, after right
multiplication by $Q_c^{-1}$, are bounded by the stated exponentially small
operator error. Weyl's singular-value inequality and
$\sigma_j(D_v)^2=v^2+(1-v^2)\sigma_j(D)^2$ then transfer the determinant
to $p_{e^{-T}}$ with the claimed dimension factor. The positive-mass
normalization costs $Z_{e^{-T}}/Z_m\le\exp(CD_*)$, as used in the long-tail
bound. For the general tails, the divisor is paid by the floored product
$C_m(\beta^{-1})$ and the cited pressure moment. The exceptional event costs
its stated $\mathbb P_m$ probability. The scale relations
$D_*=o(Vs)$ and $Vs=o(V\beta^{-1-1/440})$ make these errors smaller than the
claimed target.

The checker is a finite algebraic and rational-arithmetic check, not a proof
of the uniform analytic or probabilistic estimates above. It passed as run.

## Commands and scope

Commands run in the repository:

```text
git status --short
git rev-parse HEAD
git show --no-ext-diff --stat --oneline b7057b978cce909f4e886097e0a76bbe2ef35576
git diff --no-ext-diff --unified=80 bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec b7057b978cce909f4e886097e0a76bbe2ef35576 -- n1/research/overlap_adjoint_20261205/overlap_spatial_filter_dec22.md n1/research/overlap_adjoint_20261205/overlap_spatial_expansion_dec22.md n1/research/overlap_adjoint_20261205/check_overlap_spatial_filter_dec22.py
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_spatial_filter_dec22.py
```

The checker printed `PASS 52866`. Scope was the two named derivations, their
relevant cited estimate interfaces, and the named checker. No other file was
edited by this review.

Signed: OpenAI Codex GPT-6.x Luna
