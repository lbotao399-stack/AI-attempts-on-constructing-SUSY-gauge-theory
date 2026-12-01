# Full fixed-volume ultraviolet convergence: the quantitative comparison

Task: [#112, october-pure-reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Pure October source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, unchanged submission.

**Claim reconstructed here.** For one fixed physical period, any fixed finite family of the actual renormalized lattice insertions has a full ultraviolet limit. The decisive comparison error is

\[
\boxed{
\frac{
2\exp\!\left(
|\mathrm{Site}(A.S.\mathrm{side}(k,p))|\,\mathrm{Vac.treasury}(A,k)
+|V|(x+y+2)
\right)}
{\mathrm{Poly.toll}(Z,a)}
\exp\!\left(-\frac{(A.\mathrm{budget}(j)).B}{64}\right).
}
\]

Here the identifiers are those of `Sever.refreeze` and `Sever.echoes`: `A` is the fixed `Levels`, `k` is a fixed coarse level, `j > k` is an intermediate level, `p` is fixed, `V` is the finite set of requested insertions, `a` is the requested whole-word marker, and `Z` is the positive source-weight family. The bounds `x,y` are bought at level `k`. In particular, the numerator is independent of `j` and of the ultraviolet cutoff. The full field/source family remains in the actual correlation on the left of the comparison.

This is a mathematical reconstruction from inspected source statements and proof bodies. The geometric inequality, complex-variable estimate, normalization cancellation, choice of scales, Cauchy argument and fixed-test passage are worked out below. The analytic source-transport estimates supplying the stated hypotheses remain imported where explicitly identified. No fresh Lean replay is claimed by this note or its registry.

## 1. The actual quantity and the order of choices

`Sever.pilot` is the original normalized Wilson moment of the requested product of actual insertions. Its inputs include the full finite family `d : V → ℕ`, `s : ∀ i, C.label (d i)`, locations `o` and motions `g`. Its comparison `Cresting` is formed from the same transported single-insertion regular and forced data `harp` and `chill` at an intermediate level. The exact definitions of their common normalization are

\[
\begin{aligned}
\mathrm{pilot}(C,d,s,p,N,o,g,a)
&=\mathrm{moment}(C.\mathrm{beta}(N,p),
 U\mapsto\prod_{i\in a.\mathrm{val}}\mathrm{seed}(C,d,s,p,N,o,g,i)(U)),\\
\mathrm{stamp}(A,N,p,m,P,a)
&=\frac{\displaystyle\int (P(U)).\mathrm{part}(a)\,
 d\,\mathrm{prior}(G,A.S.\mathrm{side}(m,p))}
{\mathrm{Wilson.partition}
 (G,A.S.\mathrm{side}(N,p),A.\beta(N,p,N))}.
\end{aligned}
\]

`part a` is the source's requested whole-word reading; no physical field is replaced. `Sever.equality` identifies the Wilson moment with the top-level `stamp` of the original source insertion. `gust_sum` then preserves its integral through the actual kernels. [Actual source definitions and equality][peat] · [Common normalization][flight]

The argument chooses its data in this order:

1. Fix `p`, the complete finite label family and the separated physical positions.
2. Choose a fixed coarse level at which those labels are admitted and the positions have the required separation and ancestry.
3. Choose positive source weights and eventual source bounds at that fixed level.
4. Given `ε > 0`, choose a finer intermediate level `j` making the displayed comparison error small.
5. Only then choose sufficiently large ultraviolet cutoffs.

The term `C.S.a N` always denotes the lattice spacing of the same family. No parameter or field family is reselected after taking a limit.

## 2. Why separated physical positions buy an increasing analytic radius

The source cover radius is exactly

\[
(A.\mathrm{budget}(m)).B
=\left\lceil(\log(A.\mathrm{clock.hatBeta}(m)))^2\right\rceil,
\qquad
A.\mathrm{clock.hatBeta}(m)
=A.\mathrm{clock.bar}
+G.\mathrm{slopeConstant}\,A.S.\mathrm{scale}(m).
\]

The scale diverges and the simple-group slope constant is positive. Thus the cover radius tends to infinity. [Calendar][history] · [`radiusB_tendsto`][e01]

There is also a necessary physical-size estimate. `Eves.price` combines the eventual inequality

\[
(A.\mathrm{clock.coverSize}(m+1))^2
\le 2(A.\mathrm{clock.coverSize}(m))^2
\]

with `A.S.block m ≥ 3` and the exact spacing recursion. Using that proof's initial level `k`, for every natural `i`,

\[
0\le
A.S.a(k+i)\,(A.\mathrm{clock.coverSize}(k+i))^2
\le
\left(\frac23\right)^i
A.S.a(k)\,(A.\mathrm{clock.coverSize}(k))^2.
\]

The right side tends to zero. For a fixed separated physical point in `NoHit` that lies on one of the nested meshes (the source's `ancestor` condition), `Gaps.some` supplies a positive physical separation and `lateAnch` preserves its exact grid address at every sufficiently fine level. Eventually the lattice separation of every distinct requested pair is therefore at least

\[
((A.\mathrm{budget}(m)).B)^2.
\]

For these ancestral points, `turns` also gives exact migration through every later blocking map. They form a dense set by `Eves.dense`. The extension to all points of `NoHit` is established later by equicontinuity and `growFrom`; it is not a conclusion of `Eves.positions` alone. [Geometry and exact recursion][eves]

### The support-cover estimate

The source's `Work.I01.answer` is

\[
\begin{gathered}
8\le B,\quad 2\le |F|,\quad
\mathrm{separation}(f(i),f(j))\ge B^2
\quad(i,j\in F,\ i\ne j),\\
f(F)\subseteq H
\quad\Longrightarrow\quad
B|F|\le64\,\mathrm{coverNumber}(B,H).
\end{gathered}
\]

Here `B,F,H,f` are the source theorem's own arguments. Its proof chooses a minimizing cover `D` and a traversal of its centers of length `N`. Every marked point is within `B` of a visited center. With the source's
`gap = B² - 2*B`, any two different marked points have traversal times separated by at least `gap`. Consequently

\[
|F|\le\frac{N}{\mathrm{gap}}+1,
\qquad
(|F|-1)\mathrm{gap}\le N,
\qquad
N\le |D|(4B+2).
\]

Since `B ≥ 8` and `|F| ≥ 2`, the exact integer inequalities give

\[
\begin{aligned}
B^2|F|
&\le 2(|F|-1)\,2(B^2-2B)\\
&=4(|F|-1)\mathrm{gap}\\
&\le4N\\
&\le4|D|(4B+2)\\
&\le64B|D|.
\end{aligned}
\]

Divide by the positive `B` and use `|D| = coverNumber B H`. This proves the stated constant `64`. The minimizing-cover and center-traversal existence are imported geometry lemmas; the displayed arithmetic is the source proof's complete counting calculation. [Geometric theorem][i01]

### Paying for complex inflation

`Carton` requires the extra source activities to involve at least two of the requested insertions. Their supports contain the corresponding marked locations. Hence `Sever.worth` obtains

\[
\exp(B/64)\le \exp(\mathrm{coverNumber}(B,H))
\]

for every nonzero such activity. The source defines

\[
\mathrm{brisk}(B)=\exp(B/64).
\]

For any `z : ℂ` with `‖z‖ ≤ brisk B`, multiplication of the extra activity by `z` can be paid by reducing its support exponent by `2`. At each support, the exact arithmetic used in `incur` is

\[
\begin{aligned}
\|z\|\,
e^{(\mathrm{supportExponent}-2)\mathrm{coverNumber}(B,H)}
&\le
e^{\mathrm{coverNumber}(B,H)}
e^{(\mathrm{supportExponent}-2)\mathrm{coverNumber}(B,H)}\\
&=e^{(\mathrm{supportExponent}-1)\mathrm{coverNumber}(B,H)}\\
&\le e^{\mathrm{supportExponent}\,\mathrm{coverNumber}(B,H)}.
\end{aligned}
\]

All original regular and forced source budgets remain in `Served`; the inflation concerns its extra source interactions. `garnish` provides the resulting `Served` statement for the same `restore` expression. [Definitions retaining both source sectors][accent] · [Inflation proof][sever]

## 3. The holomorphic comparison retains the actual integral

In `Flight.lean`, `A` denotes the actual `RG.History`; its fixed `Levels` are `A.levels`. At fixed `N,p,j`, `omissions` obtains the actual `Served` witnesses `P₀,P₁`. Its local definitions are

\[
\begin{aligned}
f(z)&=\mathrm{restore}
 (A.\mathrm{rep}(N,p,j),X(j),M_0(j),zP_0,zP_1),\\
Y(z)&=\mathrm{stamp}(A,N,p,j,f(z),a).
\end{aligned}
\]

`f(1)` is the full source density being compared. `f(0)` retains the transported regular and forced single-insertion data and the complete underlying gauge density. It is an auxiliary endpoint of the comparison; the actual physical word is `Y(1)`.

`Sever.paidB` proves that `Y` is complex differentiable on the exact disk

\[
|z|<\mathrm{brisk}((A.\mathrm{budget}(j)).B).
\]

Its proof uses the finite marker algebra's polynomial operations, measurability of the complete regular and forced expression, the support-budget estimate just proved, and an integrable bound on that fixed finite lattice. The cost used only to justify holomorphy may depend on `j`; the following bound on `Y` has the stronger dependence needed for convergence. [Holomorphy and its explicit finite-lattice majorant][cloak]

### Transporting the bound to a fixed level

For every point of that disk, `Retain.waft` transports `f(z)` from `j` to one fixed `k < j` through the actual normalized blocking kernels. At `j` its purchased support exponent is reduced by `2`; at every lower level the conclusion restores the full retained support exponent. The supplied `Wakes` and `Retain` obligations retain the same individual source insertions, their forced data, and the exact one-step identities. This is an induction using `Duty.pre`, not an estimate on an independently selected coarse density. [Exact retained induction][shave]

`gust_sum` gives the exact equality of the corresponding integrals. The denominator of `stamp` remains the original fine Wilson partition. At the fixed level, `charges` applies the complete source norm bound and actual gauge-density positivity. It obtains

\[
\forall |z|<\mathrm{brisk}((A.\mathrm{budget}(j)).B),\qquad
|Y(z)|\le
\mathrm{refreeze}(A.\mathrm{levels},p,k,x,y,a,w(k)).
\]

The precise source definition is

\[
\begin{aligned}
\mathrm{refreeze}(A,p,k,x,y,a,Z)
&=
\frac{\exp\!\left(
|\mathrm{Site}(A.S.\mathrm{side}(k,p))|\,
\mathrm{Vac.treasury}(A,k)
+|V|(x+y+2)
\right)}
{\mathrm{Poly.toll}(Z,a)},\\
\mathrm{Poly.toll}(Z,a)&=\prod_{i\in a.\mathrm{val}}Z(i)>0.
\end{aligned}
\]

The positivity also holds for the empty word, whose product is `1`. The `Vault` bounds used here are exactly

\[
\forall i,U,\quad Z(i)|\mathrm{harp}(k,i,U)|\le x,
\qquad
\forall i,U,\quad
\sum_{\text{boxes}}Z(i)|\mathrm{chill}(k,i,\text{box},U)|\le y.
\]

The complete per-site gauge cost is

\[
\begin{aligned}
\mathrm{Vac.treasury}(A,k)
={}&2\bigl(
 A.\mathrm{clock.allowance}(k)
 +\mathrm{PathData.loopsPrice}(
 A.\mathrm{budget}(k),2A.\mathrm{clock.hatBeta}(k),
 (A.\mathrm{params}(k)).\mathrm{paths},
 A.\mathrm{clock.loopCap}(k))\bigr)\\
&+A.\mathrm{clock.forcedAllowance}(k)\\
&+2A.\mathrm{clock.hatBeta}(k)\,
 \mathrm{baseBudget}(
 (A.\mathrm{params}(k)).\mathrm{clip},
 (A.\mathrm{params}(k)).\mathrm{paths},
 A.\mathrm{clock.hatCoupling}(k))\\
&+4\,\mathrm{Module.finrank}_{\mathbb R}(G.\mathrm{Mat})\,
 \log\!\left(\frac{16}{A.\mathrm{clock.hatCoupling}(k)}\right).
\end{aligned}
\]

The expense is extensive at the **fixed** coarse level. It is not a constant uniform in the physical period. It does not grow with the moving intermediate level `j` or ultraviolet cutoff `N`. That distinction is what makes the comparison useful. [`charges` and `refreeze`][flight] · [Source norm and denominator estimate][arbol] · [Exact treasury][treasury]

## 4. The complex Cauchy estimate supplies the vanishing factor

The source's elementary lemma `Sever.touch` states, for `S > 2`,

\[
Y\text{ holomorphic on }|z|<S,\qquad
\forall |z|<S,\ |Y(z)|\le B
\quad\Longrightarrow\quad
|Y(1)-Y(0)|\le\frac{B}{S/2}.
\]

These `S,B` are that lemma's own radius and upper bound. For every `|z| ≤ 1`, the disk of radius `S/2` centered at `z` lies in the original disk, since

\[
|w|\le |w-z|+|z|\le S/2+1<S.
\]

The Cauchy derivative estimate gives

\[
|Y'(z)|\le\frac{B}{S/2}\quad(|z|\le1).
\]

Integrating on the segment from `0` to `1`, whose length is `1`, proves the exact difference bound. `omissions` applies this with `S = brisk((A.levels.budget j).B)` and the fixed-level `refreeze` bound. Therefore

\[
\begin{aligned}
&\|\mathrm{stamp}(A,N,p,j,U,a)\\
&\quad-\mathrm{stamp}(A,N,p,j,
 \mathrm{restore}(A.\mathrm{rep}(N,p,j),X(j),
 \mathrm{tapes}(A,p,N,g,j),0,0),a)\|\\
&\qquad\le
\frac{\mathrm{refreeze}(A.\mathrm{levels},p,k,x,y,a,w(k))}
{\mathrm{brisk}((A.\mathrm{levels.budget}(j)).B)/2}.
\end{aligned}
\]

The complete source-transfer theorem `Ponds.past` supplies the `Nectar` data for the actual insertions; `Frost.upper` constructs their exact propagated `Served` density. Applying the integral identity at the original Wilson level turns the last inequality into `Sever.echoes`:

\[
\begin{aligned}
&\|\mathrm{pilot}(C,d,s,p,N,o,g,a)
-\mathrm{Cresting}(C,d,s,p,N,j,o,g,a)\|\\
&\quad\le
\frac{2\exp\!\left(
|\mathrm{Site}(C.S.\mathrm{side}(k,p))|\,
\mathrm{Vac.treasury}(C.\mathrm{path.levels},k)
+|V|(x+y+2)\right)}{\mathrm{Poly.toll}(Z,a)}
\exp\!\left(-\frac{(C.\mathrm{path.levels.budget}(j)).B}{64}\right).
\end{aligned}
\]

No absolute value of a partition function is replaced by an assumed limit. The positive partition and all scale-to-scale identities are those of the same selected history. [Complete `touch` and `omissions` proof][flight] · [Actual source-transfer supplier][pond] · [Preserved full source density][tarry] · [`echoes`][peat]

The full hypothesis list of `Sever.echoes`, with its original argument names, is:

| Original hypothesis | Exact demand |
|---|---|
| `h` | `C.path.Selected` for the same family |
| `hh` | `Ponds C W u ψ φ δ ζ r D p k N`: retained actual nonlinear/source transport, costs, bank, positive weight recursion, monotone occupancy schedule and source stocks |
| `hs`, `he` | Every requested local section is `Sound`; `C.ref (d i) ≤ k` for every insertion |
| `hM`, `hw` | Every positive source weight satisfies `Z i * paid C (d i) k N p (s i) ≤ ζ (d i) k` |
| `hx`, `hz`, `hy` | Root occupancy, root `Drake` separation, and exact `Migrating` ancestry through levels `k` to `N` |
| `hV`, `hf`, `ha` | `k < j < N` and `Drake` separation at `j` |
| `hX`, `hc` | `0 ≤ (C.path.levels.budget j).supportExponent - 2` and `2 < brisk (C.path.levels.budget j).B` |
| `hp`, `heJ` | `Vault` bounds at root `k` and at `j`, the latter using `march Z φ k j` |
| `hq`, `hφ` | Measurability of every regular and every forced source function at `j` |

Under these assumptions the inequality holds for **every** `a : B.Mode`. No bound on the total number of insertions independent of the chosen finite family is asserted. The `Ponds`/`Brine` data also provide `8 ≤ (C.path.levels.budget j).B`, used by the support-cover estimate. The root/source bound and threshold for the final application can depend on the entire chosen family.

The remaining imported analytic work at this point is explicit: `Ponds.stocks` and the `Nectar` producer, `Duty.pre` in the retained nonlinear induction, and the completed-history/source convergence used below. Their consumer proofs have been traced; their full transitive analytic estimates have not all been rederived in this note.

## 5. Why the comparison at a fixed intermediate level is Cauchy

`Rising.latter` fixes `j` before letting the original cutoff vary. `Rising.flooded` supplies `Flux` for the actual representations on this one finite lattice. `Flux` retains the same budget and clip, a Cauchy family in the completed activity space, a Cauchy actual coupling, and convergence of the actual path data. `Rising.hail` supplies `Confluence` for every retained regular and forced source function. The source's `Confluence` includes both an eventual uniform bound and

\[
\forall t>0\ \exists N\
\forall n,m\ge N\ \forall U,\qquad
\operatorname{dist}(f_n(U),f_m(U))\le t.
\]

Probability Haar integration preserves this Cauchy property: for sufficiently large `n,m`,

\[
\left\|\int f_n\,d\mathrm{prior}-\int f_m\,d\mathrm{prior}\right\|
\le\int\|f_n-f_m\|\,d\mathrm{prior}
\le t.
\]

This argument retains the complete forced-flag contribution. It does not require the masked functions to be continuous in the link configuration. The budget and flag threshold are fixed at this intermediate level. [`Flux` and denominator convergence][cement] · [`Confluence.account`][basin] · [Actual source convergence][capital]

### The normalization cannot vanish

The source first removes the common field-independent scalar, from numerator and denominator together:

\[
\begin{aligned}
\mathrm{coals}(R,U)&=e^{-R.\mathrm{scalar}}R.\mathrm{eval}(U),\\
\mathrm{lack}(R)&=\int\mathrm{coals}(R,U)\,d\mathrm{prior},\\
\mathrm{mid}(R,P,F,a)&=
\frac{\displaystyle\int
(e^{-R.\mathrm{scalar}}\mathrm{restore}(R,P,F,0,0)(U)).\mathrm{part}(a)
\,d\mathrm{prior}}
{\mathrm{lack}(R)}.
\end{aligned}
\]

`Retreat.reply` proves that this is exactly `Cresting`. Both numerator and denominator contain the same nonzero scalar factor, so its cancellation is algebraic.

For every selected history, every fixed level `m,p`, and every `N ≥ m`,

\[
0<\mathrm{till}(A.\mathrm{levels},m,p)
\le\mathrm{lack}(A.\mathrm{rep}(N,p,m)).
\]

The exact lower bound is

\[
\begin{aligned}
\mathrm{till}(A,m,p)=\exp\Bigl[
-&|\mathrm{Site}(A.S.\mathrm{side}(m,p))|
 \bigl(
 A.\mathrm{clock.allowance}(m)\\
&+\mathrm{PathData.loopsPrice}(
 A.\mathrm{budget}(m),2A.\mathrm{clock.hatBeta}(m),
 (A.\mathrm{params}(m)).\mathrm{paths},A.\mathrm{clock.loopCap}(m))\\
&+2A.\mathrm{clock.hatBeta}(m)\,
 \mathrm{baseBudget}((A.\mathrm{params}(m)).\mathrm{clip},
 (A.\mathrm{params}(m)).\mathrm{paths},(A.\mathrm{budget}(m)).\mathrm{threshold})
 \bigr)\\
-&|\mathrm{Edge}(\mathrm{Site}(A.S.\mathrm{side}(m,p)))|\,
 \mathrm{Module.finrank}_{\mathbb R}(G.\mathrm{Mat})\,
 \log\!\left(\frac{16}{(A.\mathrm{budget}(m)).\mathrm{threshold}}\right)
\Bigr].
\end{aligned}
\]

The underlying denominator argument is also explicit. For `0 < s ≤ R.p.threshold`, the source's small-link set `calm G n s` is all-good, so its forced gas is exactly `1`. On that set,

\[
R.\mathrm{eval}(U)\ge
\exp\!\left(R.\mathrm{scalar}
-|\mathrm{Site}(n)|\bigl(R.\mathrm{exCost}(A,\Lambda,\delta)
+R.\mathrm{beta}\,\mathrm{baseBudget}(R.\mathrm{clip},A,s)\bigr)\right).
\]

The source's Haar-volume lower bound is

\[
\mathrm{prior}(G,n)(\mathrm{calm}(G,n,s))
\ge
\left(\left(\frac{s}{16}\right)^{\mathrm{Module.finrank}_{\mathbb R}(G.\mathrm{Mat})}\right)^{|\mathrm{Edge}(\mathrm{Site}(n))|}.
\]

Integrating the displayed density lower bound over that set, and using nonnegativity of the actual density elsewhere, yields `Rep.denominator` with exactly the exponential and logarithmic terms shown in `till`. In this source lemma `A,Λ,δ` are its original path and activity bound arguments. The small-link Haar-volume estimate itself is imported. [Denominator proof and actual-history positivity][shelter]

The resulting `till` is independent of `N`. At fixed `j`, the denominator has a limit at least `till(A,j,p) > 0`, while the numerator is Cauchy by the preceding integration argument. Thus the quotient is Cauchy. This is `Confluence.laven`, and `Rising.latter` identifies it with `Cresting` using `reply`. The fine unstripped partition may tend to zero; this argument never assumes otherwise. [Exact positive lower bound][till] · [Common scalar cancellation and quotient][ivy] · [Original scalar behavior][scalar]

## 6. A complete epsilon argument for the actual correlation

The names in this paragraph are those of `Rising.arrives`. Its fixed root level is `r`, while the earlier `Sever.echoes` calls that level `k`.

For each requested label, `creditP` supplies one finite bound `w i`, uniform over the original cutoff sequence. The proof chooses

\[
x(i)=\frac{\zeta(v(i),r)}{|w(i)|+1}>0.
\]

The source's exact inequality is

\[
x(i)\,\mathrm{paid}(C'_n,v(i),r,f(n),p,z(i))
\le x(i)(|w(i)|+1)=\zeta(v(i),r).
\]

The denominator `|w(i)|+1` is strictly positive regardless of the sign of the initial bound. `Rising.ships` produces eventual `Vault` bounds `H,y` at this fixed root level. Define, exactly as in the proof,

\[
F_0=\mathrm{refreeze}(A.B.a,p,r,H,y,a,x),
\qquad
g(j)=\mathrm{brisk}((A.B.a.\mathrm{budget}(j)).B).
\]

These are source-local identifiers, not new hypotheses. `F₀ > 0` is fixed independently of `j,n`. The calendar gives

\[
g(j)=
\exp\!\left(
\frac{\left\lceil(\log(A.B.a.\mathrm{clock.hatBeta}(j)))^2\right\rceil}{64}
\right)
\longrightarrow+\infty.
\]

Given `ε > 0`, the proof sets `t = ε/4` and chooses `j > r` such that

\[
g(j)>2,\qquad
\frac{F_0}{g(j)/2}\le\frac{\varepsilon}{4}.
\]

An explicit sufficient inequality is `g(j) > max(2,8F₀/ε)`. After this fixed `j` is chosen, the source's eventual hypotheses supply a common cutoff threshold for:

- the `Ponds` receipts;
- the fixed-root and fixed-`j` source bounds;
- measurability at `j`;
- the condition `j < f(n)`.

Then `Sever.echoes` gives, eventually in `n`,

\[
\operatorname{dist}(p_0(n),V'(j,n))\le\varepsilon/4.
\]

`Rising.latter` supplies another threshold above which

\[
\operatorname{dist}(V'(j,i),V'(j,n))<\varepsilon/4.
\]

For both cutoffs above the maximum of these two thresholds,

\[
\begin{aligned}
\operatorname{dist}(p_0(i),p_0(n))
&\le
\operatorname{dist}(p_0(i),V'(j,i))
+\operatorname{dist}(V'(j,i),V'(j,n))
+\operatorname{dist}(V'(j,n),p_0(n))\\
&<\frac{\varepsilon}{4}
+\frac{\varepsilon}{4}
+\frac{\varepsilon}{4}
=\frac{3\varepsilon}{4}<\varepsilon.
\end{aligned}
\]

This proves the full-cutoff Cauchy property. The comparison proof does not require a convergence rate for `V'(j,n)` uniform in `j`. It fixes `j` first. [Complete actual Cauchy proof][timber]

## 7. Specialization to the actual family and all separated positions

`Rising.cinema` chooses a root level satisfying all of the following finite demands: admitted label levels, eventual positive source budgets, exact ancestry, physical separation, and `Ponds`. Separation makes the fixed-root location map injective, giving occupancy at most `1`; the already purchased occupancy schedule is at least `1`. `absolute` then proves

\[
\mathrm{pilot}(C,v,z,p,N,o,
 i\mapsto(1,\mathrm{false}),\mathrm{Stock.final})
=
C.\mathrm{numeric}(N,p,i\mapsto\langle v(i),z(i)\rangle,o(N)).
\]

The whole requested word survives this equality. [Specialization without changing labels][seat]

`Campaign.sees` sets `q n = R.T.history` and `f n = n`, uses `R.stories` as the actual source transport, `R.makes.calibrated` for its exact reference prescription, and `W.ports` for the retained source obligations. Thus the result is a Cauchy statement for `R.family` itself on `Extraction.Sequence.full`.

To extend from ancestral points, `FixedBounds` supplies the following quantified statement for every fixed finite label family and every fixed finite derivative list:

\[
\forall r>0\ \exists B\ge0\
\exists N_0\ \forall N\ge N_0\
\forall p\ \forall x,\qquad
\mathrm{spaceout}(C,r,(N,p),\mathrm{wrap}(C.\mathrm{side}(N,p))\circ x)
\Longrightarrow
|\mathrm{gKernel}(C,v,l,N,p,x)|\le B.
\]

The actual producer is `genuine R hG` through `R.financed` and `funding`. Its deep field-detector and source-budget estimates are imported here. The period-uniform bound is stronger than the fixed-period convergence conclusion; it does not give uniform convergence in a growing volume. [Exact bound contract][discrete] · [Actual supplier][literal]

On a compact subset of `NoHit`, first-difference bounds give `localLip`. `circulating` chooses

\[
g=\min\left(r,\frac{\varepsilon}{B+1}\right)>0.
\]

For fine enough mesh, the physical grid-address error is below `g/4`. If two physical points are less than `g/4` apart, their grid addresses are less than `3g/4 < g` apart. Hence their evaluated kernels differ by at most `Bg < ε`. This proves the precise eventual equicontinuity needed by `Extraction.growFrom`. [Local bounds][region] · [Grid-address estimate and equicontinuity][tuned]

`growFrom` has a direct Cauchy proof. Around a point choose a compact neighborhood; choose one ancestral point inside the equicontinuity radius. The two spatial errors are each less than `ε/4`, and the temporal error at that fixed ancestral point is less than `ε/4`. Their sum is less than `3ε/4`. Completeness gives a limit at every point. Equicontinuity passes to continuity of the limit, and compactness upgrades convergence to uniform convergence on each compact subset. No new subsequence is extracted in `growFrom`. `Campaign.purchased` uses this full-sequence result. [Exact extension proof][tame] · [Actual `sees/purchased/realUV` chain][filled]

## 8. Every fixed derivative list and every fixed physical test

The derivative step uses two additional orders of the already purchased difference bounds. `FixedBounds.taylor` gives `B ≥ 0`, `r > 0` and an eventual cutoff threshold such that, with its source variable `t = C.S.a N`, on the chosen compact patch,

\[
\|f(y)-f(x)-\mathrm{stretch}(j\mapsto P(j,x))(\mathrm{tag}(t,y)-\mathrm{tag}(t,x))\|
\le B\,\operatorname{dist}(\mathrm{tag}(t,y),\mathrm{tag}(t,x))^2.
\]

`f,P` here are the exact `gKernel` and next-difference family in that source statement. In the separate proof `from_previous`, the source reuses `t` for a fixed positive radius whose closed ball around the chosen point lies inside the compact neighborhood; it no longer denotes the lattice spacing in `FixedBounds.taylor`. That proof takes a physical step size

\[
q=\min\left(\frac{t}{2},
\min\left(\frac{r}{3},\frac{\varepsilon}{8(B+1)}\right)\right)>0
\]

inside the compact neighborhood, fixed after `ε` and before the cutoff tends to infinity. Its discrete displacement `k(i)` satisfies eventually
`q ≤ k(i) ≤ 2q` and tends to `q`. Dividing the Taylor remainder by `k(i)` yields

\[
\operatorname{dist}(W(i),D(i))
\le Bk(i)\le2Bq\le\varepsilon/4.
\]

`W(i)` is the source's difference quotient over this fixed positive physical displacement; it is Cauchy because the lower-order kernels already converge. `D(i)` is the next normalized lattice difference. The `ε/4 + ε/2 + ε/4` triangle estimate proves that `D(i)` is Cauchy. `honors` passes the Taylor bound to the limit and identifies the actual Fréchet derivative; `augments` iterates over every fixed finite list and proves smoothness. [Difference convergence][tuned] · [Derivative identification and all finite orders][wish]

The result also covers the exact forward/backward/centered difference normalization from `Reach`:

\[
\mathrm{difference}(u,t,F,x)=
\frac{F(x+u.\mathrm{fore}\,u.\mathrm{axis\_})
      -F(x-u.\mathrm{back}\,u.\mathrm{axis\_})}
{(u.\mathrm{back}+u.\mathrm{fore})\,t}.
\]

The sum `u.back + u.fore` is positive. `Reach.same` rewrites this as the finite average of unit forward differences over the full interval. Every shifted physical evaluation point tends to the same limit as the spacing vanishes. Thus the average has the same derivative limit, with no missing factor for a centered interval. This is `Cluster.tides` and `reachable`. [Exact normalization and finite-average argument][strings]

For the source's smooth compactly supported test `t` satisfying `suitable C.S p t`, the literal lattice sum is

\[
\mathrm{sumOn}(F,C.S,p,N,t)
=(C.S.a\,N)^{4n}
\sum_{x:\mathrm{Var}(C.S,n,N,p)}
t\!\left(\mathrm{tag}(C.S.a\,N,\mathrm{Lattice.lift}\circ x)\right)
F(N,\mathrm{Lattice.lift}\circ x).
\]

`stored` identifies this sum exactly with the integral of the step function on the source's right-closed fundamental domain. `Cluster` gives pointwise convergence at almost every physical point. `usable` supplies a finite bound `D` for the kernel on the test's compact support, and `Order.testSup` supplies `R ≥ 0` for the test. The integrable dominating function is precisely

\[
\mathbf 1_{\mathrm{Fund}(C.S,p,n)}\,R D.
\]

It depends on the fixed test and fixed physical period, and is independent of the sufficiently fine cutoff. Dominated convergence gives

\[
\mathrm{sumOn}(F,C.S,p,N,t)\longrightarrow
\int t(x)f(x)\,dx.
\]

`at_probe` identifies the zero-difference sum with the actual `Order.smears`. The identical argument applies after every fixed finite list of normalized differences. [Exact sum, step-integral equality and domination][smears] · [Final assembly][profiles]

## 9. Exact endpoint and dependency boundary

`Campaign.realUV` proves `PositionsUV R.family Extraction.Sequence.full`. Spelling out its order of quantifiers:

\[
\forall p,n\ \forall v:\mathrm{Fin}(n)\to C.\mathrm{book.Token}\
\exists f:\mathrm{Points}(n)\to\mathbb C
\]

such that `f` is smooth on `NoHit C.S p n`, every fixed suitable test has the full ultraviolet smeared limit, and **for every fixed finite** `l : List (Reach n)`:

- the lattice difference family has `Cluster` limit `derive f (l.map Reach.where_)`;
- its actual multilinear interpolation converges uniformly on compact subsets of `NoHit`;
- every fixed suitable test is integrable against that derivative and has the corresponding lattice-sum limit.

The cutoff threshold may depend on `p,n,v,l`, the compact set and the test. The theorem does not permit replacing them by unbounded cutoff-dependent demands. Interpolation occurs after lattice differences; the finite interpolant is not asserted to be smooth across cell boundaries. [Endpoint][profiles] · [Actual interpolation and its compact convergence proof][panes]

The subsequent `from_spec` step uses uniqueness of fixed-volume limits to identify this full ultraviolet limit with the same previously selected mixed table; the infrared subsequence remains. That is a later limiting operation and is not used to prove this Cauchy statement.

| Ingredient | Status in this note |
|---|---|
| Support-cover constant `64` and inflation expenditure | Read and arithmetic rederived, importing minimizing-cover/traversal existence |
| Holomorphic radius and Cauchy factor `2 exp(-B/64)` | Read and mathematical argument rederived; imported dominated-holomorphy theorem stated |
| Same-integral transport and fixed-level root expense | Source induction inspected; `Duty.pre` and its transitive physical estimates imported |
| Positive scalar-stripped normalization | Exact lower bound and algebra inspected; underlying gauge denominator estimate imported |
| Actual history and source coefficient convergence | `Flux`, `Rising.hail` and consumers read; `Branch.stays` and its transitive analytic proof imported |
| Cauchy at actual ancestral positions and dense extension | Quantifier order and elementary estimates rederived |
| Derivative/test passage | Explicit difference normalization, Taylor/Cauchy step and domination rederived; `FixedBounds` producer's deep estimates imported |
| Fresh kernel verification | Separate replay packet; not performed by this note or its lexical registry |
| Supersymmetric construction | No claim or extension |

The bounded result is a complete explanation of **why the comparison cost vanishes and how that proves the full fixed-volume limit**, conditional only on the explicitly named source estimates. It is not a claim that the entire October analytic proof has now been independently reproduced.

## Reproduction record

`uv_source_registry.json` records the additional declarations and separates inspected proof bodies from imported, unexpanded producer estimates. `uv_source_registry_check.json` records the actual byte/token check against both pinned source copies. The earlier supplier-chain registry remains an unchanged historical snapshot. Run the same checker with `--registry uv_source_registry.json`; it remains a lexical/file-identity check, not a Lean proof.

[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
[e01]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E01.lean
[i01]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/I01.lean
[eves]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Eves.lean
[accent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Accent.lean
[sever]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Sever.lean
[cloak]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Cloak.lean
[shave]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Shave.lean
[arbol]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Arbol.lean
[treasury]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Vac/Treasury.lean
[pond]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Pond.lean
[tarry]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Tarry.lean
[peat]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Peat.lean
[flight]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Flight.lean
[capital]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Capital.lean
[cement]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Cement.lean
[basin]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Basin.lean
[till]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Till.lean
[ivy]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Ivy.lean
[scalar]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Scalar.lean
[shelter]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Vac/Shelter.lean
[timber]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Timber.lean
[seat]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Seat.lean
[discrete]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Discrete.lean
[literal]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Literal.lean
[region]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Region.lean
[tuned]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Tuned.lean
[tame]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Tame.lean
[filled]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Filled.lean
[wish]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Wish.lean
[strings]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Strings.lean
[smears]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Smears.lean
[profiles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Profiles.lean
[panes]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Panes.lean

