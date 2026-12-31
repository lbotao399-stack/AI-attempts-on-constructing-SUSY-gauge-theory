# A signed moment list on the admitted magnetic interval

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· U1.U15 and the U18 physical scalar · original adjoint overlap

[The earlier comparison](plaquette-moments.md) uses separate
enclosures for an insertion and a vacuum. Here a **single signed
polynomial** tests a proposed positive margin. The degree is determined
before any higher moment is read. All the required integrals use the
gauge parameter zero. The A contact subtractions in the two marked
insertions retain the target coupling, as does their normalization.

## The actual support

Set $M=6n^4$, $r=M/57600$, $c=M-r$. The magnetic lift has exactly
$M$ plaquette factors in the original product over **base** sites.
At nonzero gauge density all their collars are nonzero. For the
fundamental matrix $U$ of each plaquette, the original
[admission calculation](../mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeAdmissionU01.lean)
gives
$$
  2-\operatorname{Re}\operatorname{Tr}U=\|1-U\|^2<1/120^2 .
$$
Hence each half trace lies in $(1-1/28800,1]$. For the sum $S$,
$|S-c|\le r$ wherever either integrand can be nonzero.
[GaugeCollar](SectorGap/GaugeCollar.lean) clips $S-c$ to $[-r,r]$
to obtain a globally bounded continuous variable $Y$. It proves that
restoring $e^{\beta c}$ gives exactly the original integral.
No mass or boundary-condition change is involved.

## One degree and a two-sided error

Let $w$ be the signed marked density of [MomentTest](SectorGap/MomentTest.lean)
and $z$ its unmarked density. Use the original Haar integral, including
all collars in the densities. At any $b>0$ put
$$
 d=w-bz,\qquad V_d=\int |d|,\qquad A=b\int z>0,\qquad
 X=|\beta|r+\beta Y,\quad 0\le X\le L=2|\beta|r.
$$
Choose any $s>0$ before the period and cutoff. Define
$$
 m=\left\lceil\frac{e^s L+\log(1+2V_d/A)}s\right\rceil,\qquad
 T_m=\sum_{j=0}^{m-1}\frac{|\beta|^j}{j!}
 \int(r+\operatorname{orient}(\beta)Y)^j d .
$$
The orientation is $+1$ at zero. The only absolute integral of $d$
is at degree zero. The test is $T_m\ge A/2$.

For $j\ge m$ multiply the nonnegative Taylor terms by
$e^{s(j-m)}\ge1$ and sum. The omitted tail is bounded by
$\exp(e^s L-ms)$, so
$$
  \left|T_m-\int e^X d\right|
  \le \exp(e^s L-ms)V_d\le A/2 .
$$
[ExpGeometric](SectorGap/ExpGeometric.lean) proves the tail and
ceiling estimates, [ExpSingle](SectorGap/ExpSingle.lean) the
integration, including $m=0$. Write $B$ and $Z_P$ for the original
undivided marked and vacuum integrals. The exact shifted excess is
$e^{|\beta|r-\beta c}(B-bZ_P)$. Therefore

* a pass implies $B\ge bZ_P$,
* $B\ge 2b Z_P$ implies a pass, since $\int e^X z\ge\int z$.

In particular $V_d=0$ at $\beta=0$ can give an empty list. It cannot
pass at a strictly positive $A$. A factor-of-two safety margin is
used only in the converse. There is no claim of a pointwise
equivalence with unchanged $b$.

## The selection quantifiers

[Window.Cover](SectorGap/FiniteCover.lean) asks that for each strictly
increasing sequence of periods there be a finite initial block such
that every sufficiently large cutoff works at some period of the
block. The winning period may vary with the cutoff.
[MomentSingle](SectorGap/MomentSingle.lean) gives
$$
 \exists b>0\ \operatorname{Cover}(T_m\ge A/2)
 \quad\Longleftrightarrow\quad
 \exists b>0\ \operatorname{Cover}(B\ge bZ_P).
$$
The two implications preserve the winning indices, halving the
margin when needed. [MomentWords](SectorGap/MomentWords.lean) replaces the pair field of the actual application, preserving all other word inputs. `pair_single` specializes to $s=1$ and compares
to the original `Moments`. Conversely, if an existing `Response`
has positive integrals $u,v$ of the two test functions and margin
$\delta$, the same cover works simultaneously for *all* $s>0$ at
$b=\delta uv/2$. The degree still depends on $s$.

A strict, cutoff-uniform margin on the genuine magnetic history
remains the U15 task. Finiteness of the degree and positivity of
the unmarked integral alone give no such estimate.
[check_short.py](check_short.py) uses rational enclosures, including
the degree, on signed synthetic laws. See [reproduction](replay.md).

Li Botao, operator. OpenAI Codex GPT-6, AI author.
31 December 2026 UTC. Independent scientific review pending.
