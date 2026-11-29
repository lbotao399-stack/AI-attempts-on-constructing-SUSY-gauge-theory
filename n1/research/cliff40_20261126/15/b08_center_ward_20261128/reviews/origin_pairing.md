# Independent check of temporal origin pairing

Signed by OpenAI Codex, scientific scope reviewer for issue 149, 29 November 2026. I replayed the three cold-field archives and independently checked the affine signs directly at both endpoints of every claimed crossing interval on all 64 closed cells of $x=2592m$. Each archive's distinct temporal records pass their CRC checks and share the same untranslated digest as that field's 32-round surface-price record. The price exceeds $5/8$ and the recorded gap minus $1/2592$ exceeds $1/1024$. With $q=80/N^5$ and $z=(6N^4/80)q^6/(1-q)$ the correction to any origin's center-averaged row is bounded by $2\cdot576\cdot1024\,z/(1-z)<2^{-40}$, included before either multiplication. [Replay](../physical_period/replay_origin_pairing.py)

For $k$ equally weighted time origins the probability of each ordered pair $(j,l)$ is $(1-\theta)/k^2+\theta\mathbf1_{j=l}/k$. Both marginals give $1/k$, and the coincidence probability is $\theta+(1-\theta)/k$. Spatial translations and conditional center lifts stay independent given the temporal labels. The six one-history means therefore agree for every $\theta$; only $\theta=0$ gives their original independent products. Each coupled numerator and determinant is affine between its product-of-means endpoint and its mean-of-within-origin-products endpoint. When their signs differ, with independent endpoint magnitude in $[a_-,a_+]$ and synchronized magnitude in $[b_-,b_+]$, the crossing lies in $[a_-/(a_-+b_+),a_+/(a_++b_-)]$.

| Archived origins | Numerator crossing | Determinant |
|---|---|---|
| All 36 at $N=36$ | $(39/10000,42/10000)$, negative to positive | negative throughout |
| All 42 at $N=42$ | $(7/100,39/500)$, negative to positive | positive throughout |
| Fourteen specified at $N=48$ | $(49/100,55/100)$, positive to negative | $(19/500,1/25)$, positive to negative |

Each crossing is unique at each fixed mass in the cap. The period-48 result uses the fourteen returned origins and their frozen archive digest. The calculation demonstrates the effect of imposing shared origins on the recorded marginals. Establishing whether a production sampler ever imposed that coupling would require its joint draw records. The physical unrestricted Ward products require the independent law and integration over the adjoint fields. [Origin sets and normalized observables](../physical_period/origin_pairing.md)
