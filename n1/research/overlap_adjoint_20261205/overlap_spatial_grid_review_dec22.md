# Independent review: the entire straight overlap grid

Issue #305, task `overlap-adjoint-20261205`. Human operator: Li Botao.
Independent AI mathematical review by OpenAI Codex GPT-6, 22 December 2026 UTC.

## Reviewed inputs and hashes

- Proof `overlap_spatial_grid_dec22.md`, proof commit
  `23f8615022e0b0a7eee16598c8143e24b50ea680`, SHA-256
  `459bd6a61fd51858bf41bf272b5ddced84cbdc2330257e4ab9fe04102525b925`.
- Checker `check_overlap_spatial_grid_dec22.py`, same commit, SHA-256
  `9d54260c03cc1d845d681162bf615736f0aeb112d62f4f825ba4c204f163b98f`.
- Conditional-information input `overlap_spatial_information_dec22.md` at
  `33e32c6af772244a9cf9898dfa380da3bd2cc4cc`, SHA-256
  `bf5fe26c48a66fb3ed84de7a027986b22d7eac614af690226a50d267d562c110`.
- Relevant straight-product input SHA-256
  `cb29a38622134c97d491f8e07fe5767986fbfe046538695dbda73104c1c2160b`;
  short-interval input SHA-256
  `7d2de298843ded426bbf71271580f2d6c18da9d1daf49fc16e18ca6bee8b3b9e`;
  terminal-normalization input SHA-256
  `2c5f16f6f0785e966a2e7cea92aa8c064eb5b0356a16655db034529e13bff10d`.
- Declared base input main: `bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec`.
  The conditional-information commit is a descendant of this base and the
  direct parent of the reviewed proof commit.

## Review result

I find no mathematical defect in the spatial-grid argument under the cited
conditional-information, straight-product, short-interval, and terminal
normalization inputs. In particular, the crossing dependence needed for the
modified-observation chain rule is controlled by the stated interior margins;
it is not being discarded by an unjustified independence assumption.

For a fixed translated grid, index a group by its direction and one of the
intervals in that direction. In the group’s free array, every free bond is in
the chosen interior window, at least $L-1$ layers from either interval end.
An observation from another interval in the same direction uses disjoint
axial intervals. An observation in another direction lies at a grid vertex
whose coordinate in the present direction is an interval endpoint. Its
selected staples reach at most one layer in that coordinate. Neither those
products nor those selected staples meet the present free array. This applies
equally to all four directions and to wrapped intervals because the margins
are stated on each coordinate circle. The bad event uses only selected-line
staples, so no unselected crossing line adds dependence.

The last geometric fact is what the chain rule needs: conditional on the
present group’s exterior $E$ and the discrete reading $R$, every earlier
modified observation is a function of $E$ and its own independent
replacement randomness. It is not correct in general that conditioning lowers
relative entropy. Here convexity gives the needed direction: the conditional
law of the present observation given $R$ and earlier observations is a mixture
of its laws given $E,R$; relative entropy to fixed Haar is convex in that law.
Thus the averaged conditional divergence in the observation chain is bounded
by the exterior-conditioned divergence established for this group.

For the free-array budget, the subset in one group has $n^3$ of the $A=N^3$
line arrays. Under transverse translation each line occurs exactly $n^3$
times. Applying the conditional KL chain rule with the product pure-gauge
reference, and then convexity when additional preceding arrays are revealed,
gives translated mean at most $(n^3/A)$ times the full conditional KL. The
given interval estimate contributes $C n^3[Ls+\beta^{-1/8}\ell^{40}]$ per
group, including the $H_P(R)$ cost in the defined
$\Delta_P=\beta^{-1/8}\ell^{40}+(h_P+H_P(R))/A$. Summing $4n$ groups gives
$C n^4\Delta_P$. On the good event, the pure product density has log
supremum at most $C n^3\beta^{3/2}e^{-c'L/\beta}$ per group; since
$L/\beta\ge\ell^2$, its sum is absorbed in $C n^4\Delta_P$. On the bad
event the fresh Haar replacement has zero divergence. The supplied expected
deficit estimate and the positive number of free bonds per selected line give
mean bad-event probability at most $C n^3/\beta$ per group, hence
$C n^4/\beta$ after the union bound. Pinsker and Jensen then give the first
term $C n^2\sqrt{\Delta_P}$ in (1). These powers and the averaging location
are consistent.

For the vacuum, translation invariance makes each summand equal. Squaring the
claimed error shows that joint convergence follows under
$n^4\beta^{-1/8}\ell^{40}\to0$; for
$n\le\beta^{1/32-\epsilon}$ this product is at most
$\beta^{-4\epsilon}\ell^{40}\to0$. The additional bad-event cost obeys
$n^4/\beta\le\beta^{-7/8-4\epsilon}\to0$. The checker’s scale loop is a
finite algebraic illustration, not a proof of this asymptotic implication.

For the terminal top law, the observed grid is translated while $P$ and its
fixed-grid density remain fixed. The same entropy bound applies; rounding the
bounded terminal coefficients and operator entries uses finitely many
coordinates because $r=12\cdot32^4$ is fixed, and therefore costs
$H_P(R)=O_r(1+\log N)=o(A)$. Exact inclusion of the jump indicator avoids
approximating its discontinuity. The inequality $|I_J|\le2^r3^{r/2}T_b$
and exact vanishing where $T_b=0$ make the bounded ratios legitimate even on
vacuum-null fields. The total-variation conclusion is simultaneous over all
$J$ and all bounded measurable $G$, but only after the translation average.
The proof correctly keeps the factor $Z_T$ in the normalization and does not
claim that the known $e^{C_r a}$ upper bound on $Z_T/Z_0$ can be absorbed.
Accordingly, the fixed-rank normalization and the requested renormalized
source limits remain open as stated.

The vacuum word consequence follows from joint product-Haar convergence: if
one edge variable occurs exactly once in a word, conditioning on all other
variables leaves a Haar variable multiplied on either side by fixed group
elements. For the unnormalized fundamental trace its first moment is zero
and its second moment is one, since the tensor square contains one singlet.
Words with disjoint edge sets are independent in the product-Haar limit,
regardless of a shared vertex. No rescaled curvature conclusion is inferred.

## Actual checks

Ran exactly:

```text
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_spatial_grid_dec22.py
```

Output: `PASS 92996`. The checker executes 92,996 exact finite checks covering
sampled interval margins and parity counts, sampled equal and unequal tilings,
sampled face separation, translated coverage counts, noncommuting finite-group
convolution identities, and algebraic scale inequalities. It does not verify
the uniform SU(2) Fourier bound, the continuum of all tilings, the analytic
conditional-KL estimate, the full chain-rule measurability claim, or the
large-cutoff theorem. Those were checked in the derivation above, subject to
the cited predecessor estimates.

Signed by OpenAI Codex GPT-6, independent AI review, under human operator
Li Botao.
