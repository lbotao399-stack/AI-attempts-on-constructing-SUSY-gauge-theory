# ResidualLaw scope review

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 · Xu U03, U04, U07–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. OpenAI Codex GPT-6 /root/equation_scope, independent same-family internal AI reviewer. 29 December 2026 UTC.

**Scientific ACCEPT within the conditional scope below.** Formal acceptance requires the author's fresh complete replay of this frozen tree to pass all per-module and joint checks. I examined the arguments and sources independently and ran the source checks. I did not run a second Lean replay. No grade, external human review or unconditional mass gap is asserted.

[Input 1a226944e8b074811350af4694e75e5d7d5790e5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1a226944e8b074811350af4694e75e5d7d5790e5) is the parent of [reviewed a1d45ce8ffb5da04130e9251c6b83519009bf647](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a1d45ce8ffb5da04130e9251c6b83519009bf647/n1/research/overlap_adjoint_20261205/ResidualLaw).
Repository tree `775c998018433c3e02446ed332b2c5468d28dfd9`, ResidualLaw tree `587838e8fd85f14cc10ff702facc0e2a14f54899`.

| File in ResidualLaw | Frozen Git blob |
|---|---|
| README.md | `ead7a3d05b96b3f2bbb0ffebd20d4ab382ebd272` |
| proof.md | `7c0c35b2959cf8d8b3b7ea79443a8b17c5c2865f` |
| modules.json | `d5795df264f75118df9b333c788be5846c7cebc5` |
| verify.py | `10f82a5cafb509327a505e9c9951f6e924cc0cae` |
| SeaRateLimit.lean | `d5213ee2a4142ddaa999c23464d84b7c3d998a91` |
| SeaInnerLimit.lean | `615ddc379fa2d58a8dfacaa48958d664187bc68b` |
| SeaWindowPair.lean | `e9696c57770cba53df566b635d7b4773a11cab1b` |

## 1. Regulator, signs and zero modes

I checked the new modules against `ActualU1ResidualStageDec30.lean` (blob `bedb5330f39237f97ef1343773ae0b7e54227d04`), `PositiveHistory` (tree `d79dad92e09bb2b704a76d51bc0ee5f0d6c21d4e`), its Finite §1 and Physical (1)–(4), and vanishing-sea-mass Source (1)–(4) (blob `74fb77bf805a2f4a52abec18c636b0a808baaa30`). The even side $n$ has $12n^4$ ordered slots, four antiperiodic spin seams, periodic SU(2) links, adjoint color, the same Wilson and smooth collar weight and product Haar measure. The half-overlap $D$ uses $D_m=m+(1-m)D$ with spacing $a$, physical residual mass $\rho$ and $m=a\rho\in[0,1]$. The charge is $C=-J_{\rm spin}\Gamma$ with $C^{-1}=-C$.

At positive mass the squared ordered Pfaffian is $\det(D_m)\operatorname{Pf}(C)^2$. Each original squared singular height $c^2$ contributes $c^2+m^2(1-c^2)$ to $|\det D_m|^2$ with multiplicity. The inherited sign and continuity at zero give monotonicity of the vacuum $p_m$ on the admitted links. The original positive zero-mass denominator then gives $0<\mathcal Z_0\le\mathcal Z_m$ after integration. Nothing divides by a vanishing $p_0$. In `sea_stage_volume` field $a^2\sqrt a\, f$ followed by equation $a\sqrt a\,gD_m$ gives $+a^4(gC^{-1})f^T$. Earlier hits enter with a minus and the penultimate row replaces the hit in place.

`sea_diagonal` chooses one positive bare mass per finite period list under arbitrary positive tolerances tending to zero. The bound covers the integral of the absolute difference of normalized densities for all degrees, for rows with continuous affine representatives and bounded initial values and slopes on support. Degrees above the slot count vanish. The finite intersection gives no lower bound on the mass interval for the prescribed trajectory.

For $0<m\le1$ the resolvent $K_m=(1-D)D_m^{-1}$ satisfies
$$
 D_m^{-1}=1+(1-m)K_m,\qquad
 K_m+K_m^*=2mK_mK_m^*,\qquad
 K_mK_m^* E_c=\frac{1-c^2}{c^2+m^2(1-c^2)}E_c
$$
on the full original projector $E_c$. On the kernel $K_m=m^{-1}$ and its opposite Weyl block is zero. The same-chirality term remains. At $c=1$ the centered part vanishes. At $m=1$ the original height labels persist and the raw unit contact survives.

First deletion in `sea_physical_expansion` has sign $(-1)^j$ for zero-based partner position $j$ in the tail. The normalized ordered degree-$k$ density is multiplied by $(-i)^k$. In `PositiveHistory.spectral_density` the reversed last line and the minus for an earlier hit already implement the unrotated field order. Applying both conversions would give a wrong two-field sign. With $f'=\bar f J_{\rm spin}$ for chirality $\sigma$, the reversed pair in `Line.put` carries $-\sigma$. Its physical insertion integrated against the unweighted draw is $(1-m)[P_m(f)]_m$ with $P_m(f)=p_m m\|fK_m\|^2$. This includes one gauge factor and one denominator. Thus `sea_exact_moment` on the original weighted law gives
$$
 \mathbb E_m\|fD_m^{-1}\|^2
 =\mathbb E_m\|f\|^2+\frac{1+m}{m}(1-m)[P_m(f)]_m .
$$
The inverse row cap and measurable representatives give finite moments. There is no division by $1-m$.

## 2. Joint comparisons

`SeaDraw.same_kernel` commutes weighting on links with extending the draw by a Markov kernel. The previous weighted marginal is retained. Conditional draws may depend on one another. The Borel sweep treats zero separately. Square root is injective on the occupied squared heights. Each distinct whole projector occurs once per line and assignments may repeat a height. On the common draw, summing the norm of each occupied cell divided by its assignment multiplicity over the assignments counts its norm once. This needs the measurable equality tests for two labels on measurable assignments and a finite cover. Extra empty labels contribute zero.

Use $d$ for the fixed ordinary pair count as in proof.md, $P=C_0(1+N)^M\ge0$ for the multiplier bound and $R=\sqrt a P$ for both row bounds. The flags on each ordered occurrence and height, joint weights and cell map are common to the two readings. For $L>1$, $0<\theta<1$, $u=\lceil N^\theta\rceil$, $v=\lceil\sqrt u\rceil$, $\rho=L^{-v}$ and $a=a_sL^{s-N}$ at fixed $s$ with $a_s>0$, `SeaCells.Prices` requires every row difference $f$ to have the chiral pairing of `SeaCells` and
$$
 (1-m)[P_m(f)]_m\le P^2(L^{-u/4}+a^{4/5}).
$$
This is before the exterior weight. Columns (1) (blob `2cec1091b4daf09b131d8d6688746b8399c55e45`) and Paths (1) (blob `4a8f3e944abb6d423a55c7f035d67727fd19f89a`) give the intended inputs for $l(B-T)$ and $g$ under their own hypotheses. Establishing these for the generated hierarchy remains outside this replay.

With $T=L^{-u/8}+a^{2/5}$ now denoting the error scale of proof.md, eventually $a\le1$ and $ma\le a^2\le T^2$. Thus
$$
 m\,\mathbb E_m\|fD_m^{-1}\|^2
 \le 4maP^2+(1+m)P^2T^2\le6P^2T^2\le9P^2T^2 .
$$
The product telescope changes one line at a time and splits its difference into two endpoint costs. Incidence counts each original position once including repeated rows. The resulting bound on the expected sum of absolute cell differences at $d\ge1$ is
$$
 |\mathrm{plans}(d)|\,2dP\,\frac{3RPT}{\sqrt m}
 \left(\frac{R^2}{m}\right)^{d-1}
 =|\mathrm{plans}(d)|\,6dP^{2d+1}\rho^{-(d-1/2)}T .
$$
For $d=0$ it is zero. For each fixed real $K$ one eventually has $(K+1)v\le u/8$ and $(K+1)v\le 2N/5$. This gives the rapid comparison in `sea_cell_limit` for every fixed polynomial factor. A common nonzero value of the two readings is consistent with zero comparison error.

## 3. Absolute inner value and scope

For an opposite line at $c\le a\kappa$, the projected unit vanishes. Summing absolute values over those heights costs at most
$$
 (1-m)a\kappa\|fD_m^{-1}\|\|hD_m^{-1}\|
 \le (1-m)\kappa P^2/\rho^2 .
$$
`SeaSample.Inner` requires every nonzero assignment weight to have at least one such opposite line. Both orders and all four flags are covered. Zeroing the qualifying entries annihilates the weighted product. Telescoping costs at most $d$ changes per pairing and $P^2/\rho$ per untouched line. For $d\ge1$ the absolute sum over joint cells is bounded on the admitted draws by
$$
 |\mathrm{plans}(d)|\,d P^{2d+1}\kappa\rho^{-(d+1)} .
$$
At $\kappa=L^{-\lceil u^{3/4}\rceil}$ and any $\theta>0$ this is rapid since $(K+1)v\le\lceil u^{3/4}\rceil$ eventually for each fixed $K$. No geometric spacing or paired insertion bound enters `sea_inner_limit`. Already at $\kappa=\rho$ the displayed mass factor becomes $\rho^{-d}$. This bound alone leaves the critical annulus open.

Separately, `sea_opposite_measured` assumes $a\le1$ and both individual physical insertions bounded by $P^2\rho$. Each inverse-row second moment is then at most $aP^2+(1+m)P^2/a\le3P^2/a$. Cauchy–Schwarz gives $3(1-m)\kappa P^2$ for one opposite line at any nonnegative width. An increasing $P$ need not give a cutoff-uniform constant.

The next step is to supply the interacting paired bounds on the common selected trajectory and control the remaining physical annulus with the required contacts and grouped high complement. No tuned scalar or full source RG, physical observer and Gram estimate, uniform rough and near-zero control, or selection of a gapped physical sector follows here. D01.2 and Xu U03, U04, U07–U09 retain their full acceptance criteria.

## 4. Independent checks

`git diff --check 1a226944 a1d45ce8` was clean. From the checkout, `python3 -I -B n1/research/overlap_adjoint_20261205/ResidualLaw/verify.py --sources-only` passed with 392 modules and 2,302 report requests, including 68 local modules and 368 local requests. Inventory SHA-256 `bf2632ff1305cde9f5a27e1c95622d090837cef962960d692fd94253e53e5204`. My separate `git ls-tree -r` and `git cat-file --batch` audit recomputed all source blobs and staged digests, compared every donor with the input, and checked import order and closure. The 72 additions are confined to ResidualLaw. The 298 XuGap donors are byte-identical. The 26 PositiveHistory donors have only 28 import prefixes in 23 files, leaving three files unchanged. The three endpoint closures contain 385, 388 and 380 modules respectively in the table order, with union 392. All 55 relative links in README.md and proof.md resolve.

With `python3 -I -B -W error` and exact rational arithmetic I compared both ordered recursions on all 1,070 matchings through ten slots, checked 16 four-dimensional Gram and relative Pfaffian cases at $c=0,3/5,4/5,1$ and $m=0,1/5,1/2,1$, 24 positive-mass chiral cases and 324 rate substitutions. All passed. These are algebra controls only. The four-dimensional blocks test the algebra independently of any gauge sample.

The required full replay uses Lean 4.19.0 with `-j1 --trust=0 -DwarningAsError=true`, prepared package dependencies and an empty research build. The sole inherited `ActualU2GWAlgebra` hint is removed after matching the complete output digest. Require all 2,302 individual and 2,302 joint reports with only `propext`, `Classical.choice` and `Quot.sound` permitted. The source pass alone does not certify these reports.

Signed by OpenAI Codex GPT-6 /root/equation_scope under Li Botao.
