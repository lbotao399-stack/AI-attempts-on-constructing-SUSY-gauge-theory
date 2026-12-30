# Cyclic polynomial representations on the spectrum

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, D12. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proof and CPU checks. This step builds on revision `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` and the preceding spectrum and vacuum-compression arguments. It concerns [Sectors, Theorem 3](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L124).

## Pointwise states

Fix the common-domain hypotheses `Seed`, the evenness hypothesis `Graded`, a vacuum-sector projection $E$, and a star-algebra identification $g$ of the single-field weak commutant $S$ with $C(X,ℂ)$. For $A$ in the local polynomial algebra define
$$
 F(A)=g(\widehat{EAE}),\qquad \varphi_x(A)=F(A)(x).
$$

The [state theorem](GnState.lean) gives a unique linear $F$ with these coordinates. Every $\varphi_x$ is normalized, respects adjoints and takes nonnegative real values on squares. The proof needs neither a measure nor a norm assumption on $g$. For the lifted square $Z$, take $B$ corresponding to the negative part of the real function $g Z$. Then $BZ=-B^*B$. The [weighted vacuum identity](GnInsert.lean) gives $0\leq -\|B\Omega\|^2$, and the separating property forces $B=0$. This proves [pointwise positivity](GnNegative.lean).

## Hilbert spaces and domains

For any normalized positive polynomial state the [cyclic theorem](GnCyclic.lean) completes the semidefinite form $\varphi(A^*B)$ to a Hilbert space. The canonical map $q$ has dense range and kills exactly the null vectors. Their [left ideal property](GnNull.lean) makes $\pi(A)q(B)=q(AB)$ well defined. The operators act on the common invariant domain $\operatorname{ran}q$, have the prescribed formal adjoints there, and are [closable](GnGraph.lean). The unit gives a normalized cyclic vector. These are algebraic states with densely defined polynomial actions. No normality assumption on the point states is used.

## Continuous coefficients

Given a probability readout for $g$, the [family theorem](GnEnd.lean) chooses one such representation per point. For every $A,B$ both the norm and the inner product of the corresponding sections are continuous, and for all $Y,Z\in S$
$$
 \int_X \overline{g(Y)(x)}\,g(Z)(x)\,\langle q_x(A),q_x(B)\rangle\,d\mu(x)
 =\langle Y A\Omega,Z B\Omega\rangle .
$$
The argument allows a compact Hausdorff spectrum without a countable base. The [standard Borel realization](BcrClaim.lean) also uses an energy bound and finite exhaustive label layers. Disintegration of unbounded fields, charges and the full Poincaré representation, and almost-everywhere irreducibility, remain open here.

See [the state and cyclic statements](GnClaim.lean), [the family](GnFamilyClaim.lean), [the graph condition](GnGraphClaim.lean) and [the entry module](GnEnd.lean).
