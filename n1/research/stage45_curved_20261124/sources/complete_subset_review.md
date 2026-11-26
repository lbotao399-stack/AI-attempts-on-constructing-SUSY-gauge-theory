# Separate AI review of the complete source-subset refinement

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
Issue 99, task stage45-curved-20261124. Input:
22fc7463f74da9aeb68d1882bbc27232365b4a8d.

The coordinating agent suggested equation (13a) of
[pairing_independent_source_bound.md](pairing_independent_source_bound.md);
the source agent implemented and checked it. I participated in neither
that derivation nor the source proof. This is a distinct AI review of
the whole-subset step, supplementary to the main source review. It is
not human refereeing or formal verification.

**Decision:** accept equation (13a) as the exact sum of the upper bounds
in (12a), for the complete finite original source list with nonnegative
weights and every real \(m>-1\).

For a fixed marked pair \(i<j\), write an arbitrary source subset
containing it as \(I=\{i,j\}\cup J\), with \(J\) an arbitrary subset
of the remaining marks. The complete coefficient multiplying that
pair's coincidence weight in (12a) is
\[
 \frac{\rho_i\rho_j}{1+m}
 \left(2^{1+|J|/2}-1\right)
 \prod_{k\in J}
       \frac{\rho_k\|f_k\|_{a,1;2,\infty}}{\sqrt{1+m}}.
 \tag{1}
\]
Summing over **every** such \(J\), including the empty set, gives
\[
\begin{split}
 \frac{\rho_i\rho_j}{1+m}\Bigg[
 &2\prod_{k\ne i,j}\left(
  1+\sqrt{\frac2{1+m}}\rho_k\|f_k\|_{a,1;2,\infty}\right)\\
 &-\prod_{k\ne i,j}\left(
  1+\frac{\rho_k\|f_k\|_{a,1;2,\infty}}{\sqrt{1+m}}\right)
 \Bigg].
\end{split}
\tag{2}
\]
Multiplication by the full pair-time weight in (12a), followed by the
sum over \(i<j\), proves precisely (13a). The unrestricted product term
in (12a) independently sums to the first line of (13a).

The leading factor two in (2) is essential: the two marked elements
contribute \(2^{2/2}\). Every coefficient of the brace is nonnegative.
There is no extra factorial because each ordered source subset already
labels one original exterior coefficient. Its physical ordering signs
are retained before taking absolute values.

The empty source coefficient is one. The one-mark lists contribute
no pair term. For exactly two marks the brace is \(2-1=1\), recovering
the complete two-insertion coincidence bound. Arbitrary multiple-time
coincidences remain covered by the same union bound in (12a); they have
not been deleted or identified with a product of separately mapped
sources. Dependent or over-saturated physical source coefficients can
vanish, while their nonnegative upper bounds remain legitimate.

I independently evaluated the full identity over the exact field
\(\mathbb Q(\sqrt2)\), using lists of zero through eight marks at
\(m=0\) and \(m=-3/4\), positive rational row weights, and positive
rational pair coincidence weights. All 18 complete families and all
1022 source subsets matched the closed expression exactly. This
check used a direct subset enumeration separate from the source
author's program. The general statement follows from (1)–(2).

The equality being checked is an equality between two expressions
for the **upper bound**. It is not an equality for the physical
generating functional. A conclusion that the total contact error
vanishes with the spacing additionally requires the stated uniform
time norms and control of the summed mark weights; a source family
whose size or norms grow without control is not covered by that
extra conclusion. No composite renormalization or conditional
coarse-density estimate is supplied by the subset identity.
