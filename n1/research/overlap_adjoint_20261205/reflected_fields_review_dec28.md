# Scope review of the reflected radial Wilson expansion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [wilson_reflection](FieldMatch/WilsonReflection.lean) 70–115,
[reflected_reading](FieldMatch/ReflectedReading.lean) 68–121 and
[gap_of_reflected_fields](FieldMatch/ReflectedGap.lean) 48–133.
Under the stated continuum hypotheses the reflected tests suffice to construct the radial Wilson words, their common energy weight and the required readings. The scalar estimates and the physical realization remain open.

| Item | Git object |
|---|---|
| Input | da3f6c28c4a90dfe5f7c58f419816bc693f955b7 |
| Proof | f6c1889b8cc6797d05d0c80130e11cc6b9be5849 |
| Root tree | 265e2d323e354b1683ed0c343bedd494e37f1f82 |
| FieldMatch tree | afa3ff3afb504bcce3076e2306c19074bfb19842 |
| WilsonReflection.lean | b03ca90495afa13bbae066e865bb854b30b9af4f |
| WilsonEmbedding.lean | 67377d7d90aa241fadd82fe9bc9c5549b47672ce |
| WilsonRepresent.lean | ea4c95de5c3290795031fa5c3cc9872ebe0e10d3 |
| ReflectedReading.lean | bae476048aa820a2c48416e6091cda361fd44906 |
| ReflectedGap.lean | b5d2603679443e0bfcc4145ba997bd7045f7f313 |

## 1. The actual tests

[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), lines 1608–1664 and 2071–2124, uses radius $r=e^{-t}$ and heat time $s=\sqrt r$. Let $H$ be the Hamiltonian, $P_K$ its spectral cut through energy $K$, and $\Omega$ the vacuum. For a radial combination $U$ and its proposed finite local subtraction $V$, [reflectedExpansion](FieldMatch/WilsonRepresent.lean) 43–47 takes $V$ from fields of the same parity with scalar coefficients integrable on each $[0,t]$. Each choice is fixed before the cut varies.

[shortTest](FieldMatch/ShortControl.lean) 32–44 admits either of two tests. The direct branch [heatBound](FieldMatch/HeatVacuum.lean) 56–58 asks for a vector with prescribed projections $e^{-sH}(U(t,K)-V(t,K))\Omega$ for $K\ge1$ and norm at most $B r^p$ for some $p>0$ eventually. For the compatible blocks here, a squared-norm limit through the cuts bounded by $B^2r^{2p}$ suffices by [heat_vector_cut and heat_vector_limit](FieldMatch/HeatLimit.lean) 23–54. Conversely the projected norms converge by strong exhaustion.

For the nested branch, use $(U,V)_s$ for the heat-damped vacuum product at a common cut. [HeatGram](FieldMatch/HeatGram.lean) 21–55 takes the limits as $K\to\infty$ of two differences. With $D,L$ the inner and outer truncations and $a$ the cluster dimension in Xu's test, the one-sided bounds suffice. In [HeatRates](FieldMatch/HeatRates.lean) 19–49 they give

$$
\begin{aligned}
 (U-V,U-V)_s
 &=\big((U,U)_s-(V,V)_s\big)-2\big(\Re(U,V)_s-(V,V)_s\big),\\
 \lim_{K\to\infty}(U-V,U-V)_s
 &\le 3 C r^{-2a-\epsilon}\big((r/s)^{D+1/2}+s^{L+1/2}\big)
 \le 6 C r^{2p},
\end{aligned}
$$

when $D+1/2,L+1/2\ge4a+2\epsilon+4p$. This uses the bounds on the differences themselves. Neither a fixed-separation limit nor a perturbative sign supplies them.

The finite span in [wilson_space](FieldMatch/WilsonReflection.lean) 43–67 is built from the restrictions of the actual local fields to $K\ge1$. Every linear combination has the same parity. The five edits in [HeatMatch](FieldMatch/HeatMatch.lean), [ShortVacuum](FieldMatch/ShortVacuum.lean), [ShortSpan](FieldMatch/ShortSpan.lean), [ShortBasis](FieldMatch/ShortBasis.lean) and [ShortPolar](FieldMatch/ShortPolar.lean) retain both the separation argument and the former odd specialization. In particular the constant local family with zero vacuum readings has zero blocks by `short_separating`. The dual readings on the span therefore control independent field coordinates even if the proposed list is redundant. [short_difference](FieldMatch/ShortResidual.lean) 33–64 derives a polynomial estimate for the subtracted blocks from the original product bound and the vacuum test. It imposes no separate growth condition on individual coefficients.

For a remainder bound $C e^{Nt}K^k$ with time exponent $N$ and energy degree $k$ the proof chooses an integer $j>4(N+p/2)$, then applies [heat_ope](FieldMatch/HeatOPE.lean) 42–51 with exponent $p/2$. After increasing the integer $b\ge k+j$ also to cover the original field and the finite label list, [WilsonReading](FieldMatch/WilsonReading.lean) 36–86 gives the weighted remainder bound $2(1+4\cdot2^b)e^{-pt/2}$ eventually. [WilsonLocal](FieldMatch/WilsonLocal.lean) 38–77 gives local integrability of the full lift. Subtracting the finite list preserves it.

## 2. Parity, signs and the approach to the boundary

The [site order](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TimeFamilies.lean) 32–33 and [WilsonSlots](FieldMatch/WilsonSlots.lean) 30–93 give the following check. The scalar $S$ has vacuum value $v$, $a$ is the ray current, $e$ the one-form and $b$ the moving primitive. The sites $+,-$ are $\pm rw/2$ for spatial unit $w$. Corrections restore $S$ from $S-v$.

| Slots | Ordered products | Coefficient of $v$ in the correction | Parity |
|---|---|---|---|
| 0, 1 | $b_+ S_-, S_+ b_-$ | $b_+,b_-$ | even |
| 2, 3 | $e_+ a_-, a_+ e_-$ | $0,0$ | even |
| 4, 5 | $a_+ S_-, S_+ a_-$ | $a_+,a_-$ | odd |
| 6, 7 | $e_+ S_-, S_+ e_-$ | $e_+,e_-$ | odd |

[WilsonEight](FieldMatch/WilsonEight.lean) 36–70 restores these terms before using the limit. [WilsonPrice](FieldMatch/WilsonPrice.lean) 55–76 gives the spacing and cut powers from the separated product. [WilsonVelocity](FieldMatch/WilsonVelocity.lean) 45–73 retains $r/2$ in both words. In the notation of [InwardWords](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/InwardWords.lean) 34–46 the resulting combinations before the linear vacuum subtraction are

$$
\begin{aligned}
 N&=\tfrac r2(e_+ S_--S_+e_-),\\
 M&=\tfrac r2(b_+ S_--S_+b_-+e_+a_-+a_+e_-).
\end{aligned}
$$

The last plus follows from $-e_-a_+=a_+e_-$ at spacelike separation. Xu's later centered formulas remove $v r(e_+-e_-)/2$ and $v r(b_+-b_-)/2$ respectively.

[WilsonRadial](FieldMatch/WilsonRadial.lean) 39–89 keeps the physical $w$ fixed in the fields while approaching through $w+\alpha e_0$, with $e_0$ the time unit vector and $\alpha\downarrow0$. At fixed $d>0$ and finite $t$, [radial_products](FieldMatch/RadialProducts.lean) 49–69 gives both limits. [WilsonLimits](FieldMatch/WilsonLimits.lean) 55–100 applies uniqueness of the positive-time limit after using linearity of the one-form. For the normalized spinor $z$, with components `z.1` and `z.2` as in Lean,

$$
 N(z)=\texttt{z.1}\,N(1,0)+\texttt{z.2}\,N(0,1).
$$

Both basis spinors pass the determinant condition. [WilsonPair](FieldMatch/WilsonPair.lean) 23–61 concatenates their lists, takes the smaller positive decay exponent, and gives a linear ray for every spinor. The asserted identification with the radial product uses normalized spinors. The even test remains at the requested spinor. No interchange of a boundary limit and the short-distance limit is used.

## 3. A single weight for both lists

For $\ell=b+1$, [WilsonCut](FieldMatch/WilsonCut.lean) 20–104 uses the inverse weight on the band. The damping is $(1+H)^{-\ell}$ on the positive spectrum. The two symbols use the same nonnegative part of energy. Thus

$$
 \operatorname{weightedCut}(X)=P_d(1+H)^\ell X(1+H)^\ell P_d,\qquad
 \|\operatorname{weightedCut}\|\le (1+d)^{2\ell}.
$$

Sandwiching once more by the damping recovers $P_d X P_d$. The family over all $d>0$ is injective by [heat_unique](FieldMatch/HeatOPE.lean) 23–37. [WilsonEmbedding](FieldMatch/WilsonEmbedding.lean) 34–107 uses this uniqueness to get a linear lift $f$ on the subspace admitting every required cut at this weight. For an algebraic projection $p$ onto that subspace, the lift on all labels $u$ is

$$
 f(pu)+(1+H)^{-\ell}\,C.\mathrm{full}(u-pu,1)\,(1+H)^{-\ell}.
$$

Here $C.\mathrm{full}$ is the original linear field reading. For $0<d\le1$ nesting gives $C.\mathrm{full}(u,d)$ after applying the cut. For every fixed $u$, the second term vanishes at all sufficiently large weights since $u$ is then liftable. This proves no uniform growth degree over all labels and needs no continuous projection.

[ReflectedArc](FieldMatch/ReflectedArc.lean) 52–108 uses only low cuts for the possibly infinite dotted tensor list. For the primitive it uses the high-cut assertion on the single sum of two labels. [WilsonPrimitive](FieldMatch/WilsonPrimitive.lean) 24–27 is valid by definitional equality. [ReferenceFrame](FieldMatch/ReferenceFrame.lean) 25–26 and 55–79 fixes the reference vector and angular data entering [CollisionDescent.select](../mass_gap_formal_20261227/XuGap/CollisionDescent.lean) 54–65 independently of the chosen radial realization. Thus the value at $b=0$ in the point hypothesis does not assume a valid field at weight one.

[WilsonRepresent](FieldMatch/WilsonRepresent.lean) 49–72 chooses a word recovering the total field. Its zero fallback is excluded on the required tail by `wilson_reflection`. The latter constructs a witness retaining the proposed subtraction. The selected word need not retain its individual coefficients. At fixed weight, uniqueness gives equality of total fields for $t\ge0$, hence equality of integrals on $[0,t]$. For the same finite part, [WilsonWord](../mass_gap_formal_20261227/XuGap/WilsonWord.lean) 17–25, 70–72 and 108–114 and [uniqueness](../mass_gap_formal_20261227/XuGap/FinitePart.lean) 53–63 give equal local and integrated finite parts.

[WilsonLists](FieldMatch/WilsonLists.lean) 19–31 intersects both finite collections of tails before selecting the two values by the pair $(z,w)$. A duplicate therefore has one reading, even across distinct chart lists. [ReflectedGap](FieldMatch/ReflectedGap.lean) calls `gap_of_interior_fields`. Its conclusion agrees byte for byte with both the radial and interior theorems, including a single positive threshold for the vacuum projection and joint mass bound.

The physical sector, [magnetic and pair inputs](FieldMatch/ReflectedGap.lean), normalized currents, stress and axial identities, charge and spin data, locality, cyclicity, graded fields, [angular Wilson expansions](FieldMatch/ArcWilson.lean), frame and arc conditions, finite modes, tensor and point expansions and the three reflected tests remain hypotheses. This result awards no [U1](../mass_gap_formal_20261227/COMPLETION.md) or construction credit.

## 4. Checks

I used `git diff --check`, `git archive`, `git ls-tree` and isolated Python hash, import, declaration and statement comparisons. All 25 changed files are in FieldMatch. All 319 matching modules are reachable from `ReflectedGap`. I counted 391 internal import edges and 1,031 reports. The 18 new modules have 50 reports. The 23 changed Lean files match the direct inputs, with 64 recorded reports listing only `propext`, `Classical.choice` and `Quot.sound`. I checked the reports supplied by the author. The author supervises the clean replay separately.

I matched 1,265 frozen source blobs from `7b72523421c6cbf519dd818ef1742df0d329fef5`, `03b11175347e48548a4370d8c6b165182f017add` and `ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8` and regenerated the two aggregate byte strings. The 1,267 parent sources and 6,219 reports match their recorded audit. All 918 common Xu pins agree with the 1,347-module H1 package. The 429 additional modules are outside this graph. The official package tree stays `3a3931c80a458f0cf04c2de9cfecdb2a48f0ff97`.

As a separate finite check I used energies $0,1/2,1,1,3$, weights $1$ through $5$, band endpoints $1/4,1/2,1,2,3$, and a prescribed first-coordinate subspace with projection $(x,y)\mapsto(x+q y,0)$ for $q=-2,0,3$. In the five-state basis with row and column labels $i,j$ numbered from zero, the two input matrices have entries $1+2i-j$ and $2-i+3j$. For integer $x,y$ from $-2$ through $2$ I checked 9,375 exact linearity cases and 31,875 rational band readings. Dropping the inverse weights failed 8,160 readings. Using the full label in the complement term failed 7,620. This tests only the extension identity. For two Gaussian integers with all four coordinates from $-4$ through $4$, the Gram identity above passed 6,561 cases. Reversing the cross sign failed 6,176.

| Evidence | SHA-256 |
|---|---|
| Xu v2 | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | 88f7fa98e74445f30d878ba856ed5cd0bfe937931c7f8e12f327b48d65fd248d |
| [Matching driver](FieldMatch/verify_match.py) | dba2da6432dfe7b386b6c173180a7c3276de367782f219d40d6f10388f21bb1f |
| Matching inputs | 139d6fe5f65cc5105d4c86ae16b15a5490fe3c92b008c74ada869cfeefdf75fa |
| 23 direct logs, sorted compact JSON pairs of module and SHA-256 | 67fd0cee692a0fa45c4ff951de8092c3b4189b400ee1898a10e86bc7298331d0 |

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
