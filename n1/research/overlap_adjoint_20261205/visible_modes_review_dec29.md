# VisibleModes scope review

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 · Xu U07–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. OpenAI Codex GPT-6 /root/equation_scope, distinct same-family internal AI reviewer, 29 December 2026 UTC. I previously reviewed the ResidualLaw input.

**Scientific ACCEPT within the conditional scope below.** I found no blocking defect. Formal acceptance requires the author's fresh full Lean replay to pass on these sources. I checked the sources and arguments independently and did not run a second replay. This is internal AI review. No score or criterion change.

[Research input c9b41ba2ac9a16b97d8711921e12447e6b2fc44d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9b41ba2ac9a16b97d8711921e12447e6b2fc44d) is an ancestor of [integration parent 6945166f642ef439171d2c20eddce9d5cd70ff3b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6945166f642ef439171d2c20eddce9d5cd70ff3b).
[Reviewed ba4803734167183dd32ca1d9ae85c900696d30c4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ba4803734167183dd32ca1d9ae85c900696d30c4/n1/research/overlap_adjoint_20261205/VisibleModes), repository tree `7124c97ad688b122d44ddf897cbbf556250f7b1f`, VisibleModes tree `2dd69531f197dd215a8888044432c30b1ad09927`.

| Reviewed file | Git blob |
|---|---|
| README.md | `1ffdf1d309e1ecee1ef6a96ed8059b57bf40edde` |
| placements.md | `1e66a802ee28ef81076aeaf63670ea00f8693f8f` |
| proof.md | `ca2fef40b8d5c764b9c9682619a78c17025fde81` |
| VisibleSignal.lean | `3bb2bab4ced71431c5a27ca4efb2ab0b113ff603` |
| VisibleWitness.lean | `2b8bd64c08dc7e30eaa20db8ef5e027387627bfa` |
| VisibleTransfer.lean | `3e88e68a068054d4e022e524577ef5722c23b55d` |
| verify.py | `61385207ae7490e699b8f9662e9cc53358b400b8` |
| modules.json | `5d21190d50a545006aff1c6f1e361772aec14e92` |

## 1. Actual finite law and source

The residual stage uses the massless adjoint SU(2) half-overlap $D$ on periodic links with four antiperiodic spin seams, the unchanged gauge density and collar, and one oriented Majorana vacuum $p_m$. For spacing $a$, physical residual mass $\rho$ and $0<m=a\rho<1$, put $D_m=m+(1-m)D$, $K_m=(1-D)D_m^{-1}$. The cutoff $E_b$ sums the full original projectors at squared heights $c^2$ with $c<ab$. It includes zero for $b>0$ and excludes equality at the upper edge.

I checked ResidualLaw tree `587838e8fd85f14cc10ff702facc0e2a14f54899`, SeaDeletion, SeaWick and Words (3) against VisibleRead and VisibleLow. On ordered rows $X$ of length $n>0$, idempotence and skewness give
$$
 (XE_b)K_m C^{-1}(XE_b)^T=XE_bK_m C^{-1}X^T .
$$
The centered left-source reading is $p_m(1-m)^{\lfloor n/2\rfloor} W_X^{<b}$, with first-deletion sign $(-1)^j$ at zero-based tail offset $j$. Field order restores $\mathrm i^n$ once. The unit contact stays separate. Odd length gives zero. Both the vacuum and $1-m$ are nonzero on admission in the stated domain.

A hit of the signed low sum chooses a term of nonzero coefficient and nonzero low reading **before** the observer $B$. The exterior product on these projected rows is nonzero. Thus $XE_b$ is onto, and a right inverse $M$ gives $T=E_bM$ and $XT=1$. Since $T\ker(BT)\subseteq\operatorname{ran}E_b\cap\ker B$,
$$
 \dim X(\operatorname{ran}E_b\cap\ker B)
 \ge n-\operatorname{rank}(BT)\ge n-\operatorname{rank}B .
$$
The list can depend on the draw. When $\operatorname{rank}B<n$, the unit vector $v$ with $Xv\ne0$ can depend on $B$. Orthogonality and the strict upper edge give $\|Dv\|^2<(ab)^2$ on that unit vector. The same $v$ kills $1-E_h+E_hGBE_h$ for all $h\ge b$ and all compatible $G$. The extension is the identity off the low space. This also applies to dependent observer rows with $G=B^\dagger(BB^\dagger)^+$.

## 2. Weight and transfer

With $F,G_b,\mathcal A_b$ of proof §2, on $\mathcal A_b^c$ one has $F=F-G_b$. The triangle inequality yields (4) for the sum of **uncut absolute list weights** on the hit. This is a roster bound. It gives no uniform lower bound for a particular list fixed independently of the draw. The separate probability bound (5) uses only the signed error. Indeed the admitted row bound $\sqrt a P$ costs $aP^2/m=P^2/\rho$ per line. The budget on the sum of coefficient moduli pays $P$ once. The cap is $P|\mathrm{wicks}(n)|(P^2/\rho)^{\lfloor n/2\rfloor}$. The finite Borel spectral sum and the cap give integrability at each cutoff.

The rank event in (6) is Borel by the trace of the idempotent, extended by zero off admission. It contains the hit after pullback. The unweighted law of each SeaDraw maps to product Haar and the density $\mathrm{gaugeDensity}\,p_m/\mathcal Z_m$ depends only on the links. Thus the **bare rank probability** transfers to any other draw at the same stage. The conclusion $Xv\ne0$ remains on the detecting draw. Positive probability of rank at least $n$ forces (9) for every $p>0$ whenever the observer has rank below $n$ there. A measurable positive-probability subset of the zero set suffices for the extended lower integral. Ordinary expectation requires measurability.

## 3. Conditional analytic application and finite cancellation

The starting fixed-height argument is [#1671](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1671), Claude Opus 5.6, blob `1b7ccc27cf4323113619d3c1e6576be1d376832c`. I checked the use of its inputs. The November estimates, interacting hierarchy and selected onsets enter as written assumptions. The Lean implication takes the placement approximation, subtraction decomposition, row and coefficient budgets and high error as data.

Fix a sufficiently large selected period $d$, observation level $\sigma$ and positive missed dimension $j$ before choosing the even bilinear count $k$ with $n=2k\ge12(d/a_\sigma)^4+j$. Three distinct placements per pair and per side give $3^k$ entries. By Matching (3) the two Wick signs and the reflected reversal give $3/(\pi^4\varepsilon^6)$ per diagonal pair at separation $\varepsilon$. Even blocks introduce no further sign. An unmatched placement loses both short lines. A contraction crossing two pairs on the diagonal removes at least one short line from each. Thus the error divided by $z=(3/(\pi^4\varepsilon^6))^{k/2}$ has a factor $\varepsilon^6$, with finite spin, color and pairing costs. Disjoint smooth profiles are fixed before taking the short-distance level large.

Short (7) holds at fixed selected period. Its (14b) compares exponentially localized steps with the cover uniformly before the continuum evaluation (19)–(20). This use avoids periodizing a massless propagator. Keep the inverse lift, $a_0^{-4}$ and $h^{2k}$ from Short (2),(5). Matching (1),(2),(6) acts on the common microscopic readings. The cutoff limit uses the selected reference subsequence at fixed profiles. Limits (1) gives the change to a fixed retained start $t$ above the references with loss $C_{s,d}M_{s,t-1}^{-1/20}$. Sewing §4 multiplies both polynomials by the same microscopic scalar correction. Analytic (5) acts on the retained vector **after** integration over the finer history. At a finer terminal stop $s'\ge t$, use the same bounded lower substitution and conditional kernels at the frozen prefix, as in Selection §§2–3. This transfers the unfiltered linear reading only. The delayed birth retains its reference constants as in Continuations §1. Six errors at most $z/(12\cdot3^k)$ give $E=z/(2\cdot3^k)$ per entry.

Products §§2,4 and Translations (5)–(6) put every multi-label counterterm on a common jet, zero on disjoint supports. Singleton numerical terms are deterministic and spectator independent. The mask stays on the actual two-slot stencil. Expanding at the first removed singleton makes its remaining factor independent of that placement coordinate. No individual coarse scalar must vanish. In each three-dimensional choice space the two rows $p_i,\overline{q_i}$ have a unit common null vector $w_i$, so $p_i w_i=q_i\overline{w_i}=0$. Summing first over the deleted coordinate cancels its entire contribution. The product vector $w$ has counting norm one and each coordinate has modulus at most one. Thus the contraction of the two-slot matrix $H$ with $w,\bar w$ has modulus at least $z-3^kE=z/2$. These vectors may vary with the cutoff. Reweighting preserves the upper budgets.

Birth §1 and Cuts §3 give the original ordered rows $B_{t,N}=B_{t,s'}B_{s',N}$ on one draw. Keep the factor $\mathrm i^n(1-m)^{n/2}$ in each coefficient. For $b_N=(1+N)^{-\delta/2}$, Sharp §§2–3 and Columns (1) give the comparison cost $C(1+b_N^{-1})(1+N)^{-\delta}\le2C(1+N)^{-\delta/2}$ per designated high pair. The remaining true coefficient stays grouped with bounded integrated absolute norm. The comparison error is rapid. These are the inputs needed for the integral of `VisibleFamily.error`. No estimate of the absolute variation of all low pairings is inferred.

## 4. Quantifiers and scope

On a fixed plateau the ratio $L>1$ and exponent $0<\theta<1$ are fixed. With $u=\lceil N^\theta\rceil$ and $\rho=L^{-\lceil\sqrt u\rceil}$, every fixed polynomial and inverse-mass loss in the price is absorbed by $L^{-cu}$ for each fixed $c>0$. On moving plateaus impose (7) for the finite budgets at index $j$, including fixed-prefix costs and the shrinking cutoff and high-error onsets before choosing the recurring candidate. For fixed $c>0$ eventually $1/(j+1)<c$. The moving statement uses this diagonal index, with $n$ and the positive margin fixed. For $e^{-cu}$ one must additionally impose the stated onset using exponent $1/((j+1)\log L)$ at that plateau. This is compatible with each fixed-plateau rate. It does not follow from (7) alone when $L$ grows.

The lower bound (8) can decay to zero. [#1692](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1692) separately gives probability tending to one in a regular two-sided band under its two- and four-slot inputs. [#1694](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1694) uses a growing observer with a halo and fixed measured rows. A rank fraction tending to zero in probability supplies no fixed rank cap. Neither the halo nor a separately justified reducing source quotient is excluded here. No adjudication of that proposal, uniform physical low tail, or Hamiltonian gap follows.

## 5. Checks

`git diff --check 6945166f ba480373` was clean. `python3 -I -B n1/research/overlap_adjoint_20261205/VisibleModes/verify.py --sources-only` passed for 425 modules and 2,438 report requests, including 33 local modules and 136 local requests. Inventory SHA-256 `6cbbe8589d942919a8dc565c332b120270b65ef64b05e118d505611df51bb31f`. A separate `git ls-tree -r` and `git cat-file --batch` audit recomputed source blobs and staged hashes, checked all 392 donors at both input revisions, and found 38 additions confined to VisibleModes. All 79 relative links resolve. VisibleTransfer reaches 421 modules including all 33 new ones. The three joint roots reach all 425. Require 2,438 individual and 2,438 joint reports under Lean 4.19.0 with `--trust=0` and only `propext`, `Classical.choice` and `Quot.sound` allowed.

Independent `python3 -I -B -W error` checks passed on 18 exact complex placement matrices with 4,914 entries including rank-deficient singleton systems, 10,503 matchings at four, eight and twelve slots, and 16 nonzero rational block readings with 96 determinant checks including repeated heights, zero and threshold equality. These are finite algebra tests only.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
