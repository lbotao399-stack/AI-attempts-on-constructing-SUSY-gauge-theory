# One calibrated history: interval selection and the uniform running law

Task [#112][task]. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, unchanged October submission.

This note reconstructs the interval argument that selects a complete physical history, followed by the full error accumulation proving the leading running law. The one-step physical activity and drift estimates are inputs supplied by the construction; their existence is not inferred from interval selection. Source names are retained throughout.

## 1. The one-step contract and its exact domain

`a : Levels G` is one fixed calendar, path schedule and family of budgets. `R : Recipe a` fixes the permitted path, retention, starting and next-step predicates. For a fixed ultraviolet cutoff `N` and period `p`, the source's `R.Issues N p` supplies:

1. A continuous family of bare representations across the complete top coupling interval.
2. For each `m < N`, a continuous coarse output on any closed parameter interval whose incoming representations are lawful and whose incoming couplings lie in the level `m+1` band.
3. For every parameter on that interval, the full density identity and the retained recipe conditions.

`Lives` contains path, clip, budget and activity obligations. The output coupling need not already belong to its next band. The source keeps that distinction in its types. [Full contract][criteria]

For a coarse representation `u` at level `m` and a fine representation `v` at level `m+1`, `R.Relays N m p u v` contains

\[
\begin{aligned}
u.\mathrm{eval}
&=(a.\mathrm{clock.op}(m,p)).\mathrm{push}
   (v.\mathrm{beta},v.\mathrm{eval}),\\
\left|v.\mathrm{beta}-u.\mathrm{beta}
 -G.\mathrm{slopeConstant}\log((a.S.\mathrm{block}(m)).\mathrm{val})\right|
&\le(a.\mathrm{params}(m+1)).\mathrm{drift}.
\end{aligned}
\]

The first equality is at every coarse link configuration and retains the whole represented density. The second is the source's actual drift receipt. Its coefficient is not recalculated by this note.

The schedule obeys

\[
\begin{aligned}
a.S.\mathrm{scale}(0)&=0,\\
a.S.\mathrm{scale}(m+1)
&=a.S.\mathrm{scale}(m)
  +\log((a.S.\mathrm{block}(m)).\mathrm{val}),\\
a.\mathrm{clock.hatBeta}(m)
&=a.\mathrm{clock.bar}
  +G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m).
\end{aligned}
\]

Each block factor is at least `3`, so each logarithmic increment is positive. The group is simple, so `G.slopeConstant > 0`; the reference coupling `a.clock.bar` is positive. [Calendar and history][history] · [Schedule][schedule]

The prescribed band is

\[
\mathrm{band}(a,m)=
\left[\frac12a.\mathrm{clock.hatBeta}(m),
       2a.\mathrm{clock.hatBeta}(m)\right].
\]

The actual paid construction also provides `Drifting a`:

\[
\frac{(a.\mathrm{params}(m+1)).\mathrm{drift}}
 {\log((a.S.\mathrm{block}(m)).\mathrm{val})}
\le\frac{G.\mathrm{slopeConstant}}4.
\]

`Drifting.pay` obtains it from the same paid level data. This is a separate hypothesis from continuity of the local reset. [Drifting and payment][reach]

## 2. The narrower barriers and their explicit margins

`FullVolume.low` and `FullVolume.high` are the source's barriers

\[
\begin{aligned}
\mathrm{low}(a,m)
&=\frac34a.\mathrm{clock.bar}
  +\frac58G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m),\\
\mathrm{high}(a,m)
&=\frac54a.\mathrm{clock.bar}
  +\frac32G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m).
\end{aligned}
\]

Both lie in the prescribed band. The exact endpoint differences are

\[
\begin{aligned}
\mathrm{low}(a,m)-\frac12a.\mathrm{clock.hatBeta}(m)
&=\frac14a.\mathrm{clock.bar}
  +\frac18G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m)>0,\\
2a.\mathrm{clock.hatBeta}(m)-\mathrm{high}(a,m)
&=\frac34a.\mathrm{clock.bar}
  +\frac12G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m)>0,\\
\mathrm{high}(a,m)-\mathrm{low}(a,m)
&=\frac12a.\mathrm{clock.bar}
  +\frac78G.\mathrm{slopeConstant}\,a.S.\mathrm{scale}(m)>0.
\end{aligned}
\]

Suppose the incoming fine coupling is exactly the lower barrier. The one-step drift gives

\[
\begin{aligned}
u.\mathrm{beta}
&\le v.\mathrm{beta}
 -G.\mathrm{slopeConstant}\log((a.S.\mathrm{block}(m)).\mathrm{val})
 +(a.\mathrm{params}(m+1)).\mathrm{drift}\\
&\le\mathrm{low}(a,m+1)
 -\frac34G.\mathrm{slopeConstant}
       \log((a.S.\mathrm{block}(m)).\mathrm{val})\\
&=\mathrm{low}(a,m)
 -\frac18G.\mathrm{slopeConstant}
       \log((a.S.\mathrm{block}(m)).\mathrm{val})\\
&<\mathrm{low}(a,m).
\end{aligned}
\]

At the upper fine barrier, the other half of the same drift inequality gives

\[
\begin{aligned}
u.\mathrm{beta}
&\ge v.\mathrm{beta}
 -G.\mathrm{slopeConstant}\log((a.S.\mathrm{block}(m)).\mathrm{val})
 -(a.\mathrm{params}(m+1)).\mathrm{drift}\\
&\ge\mathrm{high}(a,m+1)
 -\frac54G.\mathrm{slopeConstant}
       \log((a.S.\mathrm{block}(m)).\mathrm{val})\\
&=\mathrm{high}(a,m)
 +\frac14G.\mathrm{slopeConstant}
       \log((a.S.\mathrm{block}(m)).\mathrm{val})\\
&>\mathrm{high}(a,m).
\end{aligned}
\]

These are the two strict crossings in `Arc.crosses`. Their exact margins are one eighth and one quarter of the leading increment. The incoming parameter-to-coupling map is only assumed continuous. [Arc definitions and proof][arc]

## 3. The interval lemma requires no monotone inverse

The source's `narrow` has a continuous real function `f` on `[x,y]`, with

\[
x\le y,\qquad f(x)\le d\le u\le f(y).
\]

Its conclusion supplies `z,w` with

\[
x\le z\le w\le y,\qquad
f(z)=d,\quad f(w)=u,\quad
\forall c\in[z,w],\ d\le f(c)\le u.
\]

The proof uses the following actual choices. By compactness and the intermediate value theorem there is a first point `w` in `[x,y]` with `f(w)=u`. There is a last point `z` in `[x,w]` with `f(z)=d`.

If a point `c` in `[z,w]` had `f(c)<d`, the intermediate value theorem between `c` and `w` would give another point with value `d` strictly to the right of `c`, hence to the right of `z`. This contradicts the choice of `z`.

If such a `c` had `f(c)>u`, the intermediate value theorem between `x` and `c` would give a point with value `u` strictly before `c`, hence before `w`. This contradicts the choice of `w`.

Thus the entire retained interval remains inside the required coupling barriers. The theorem neither selects a continuous inverse nor assumes monotonicity of `f`. [Complete interval proof][reach]

## 4. Build the entire admissible arc before choosing the coupling

`Arc R p N m` retains a complete history for every bare parameter in one closed interval. Its fields state:

- Every level from `m` through `N` is lawful and lies in its original band.
- Every adjacent pair has the exact density identity, drift estimate and recipe permission.
- The top representation is the original bare density with zero vacuum scalar.
- The top coupling is the interval parameter itself.
- At every retained level, the whole labelled representation is a `Curve` on that interval.
- The current level's endpoint couplings are exactly `low(a,m)` and `high(a,m)`.

At level `N`, restrict the supplied bare family to the interval between these two barriers. The endpoint identities are immediate because the bare family has coupling equal to its parameter.

For the induction step from `m+1` to `m`, apply the actual one-step producer on the previously retained interval. Section 2 gives the two crossings. Section 3 then gives a smaller closed interval on which the new output lies between its barriers. Retain all the previous levels on this same smaller interval and add the actual new coarse representation. Restriction preserves every existing continuity and recipe statement. This proves `Arc.bought` by decreasing induction in `m`.

The source pads unused levels to make the history a total function on the natural numbers. Every physical assertion here has `m ≤ N`; no statement about the padded levels is used.

At level zero the barriers are exactly

\[
\mathrm{low}(a,0)=\frac34a.\mathrm{clock.bar},
\qquad
\mathrm{high}(a,0)=\frac54a.\mathrm{clock.bar}.
\]

The reference coupling lies strictly between them. `Arc.covers` therefore supplies a bare parameter on the retained interval whose actual coarse output satisfies

\[
(\mathrm{Arc.replay}(\text{chosen bare parameter},0)).\mathrm{beta}
=a.\mathrm{clock.bar}.
\]

`FullVolume.rod` and its strengthened `rodB` choose such a parameter once for every `N,p`, keeping their complete arcs and the extra retention certificates. Their `History.Selected` is built from those same histories. In the actual source family,

\[
\forall N,p,\qquad
C.\mathrm{path}.\beta(N,p,0)=C.\mathrm{path.levels.clock.bar}.
\]

The coupling at the top, `C.path.β(N,p,N)`, is the resulting bare coefficient. Existence of a successful parameter does not give uniqueness of that bare parameter. [Same-history selection][rods] · [Strengthened selection][stage-rods]

### A stronger band follows for every successful nearby trial

For any `t : Trail a p` satisfying `Competes R p N 0 t`, whose level-zero coupling lies in the source's `nearby a`, the drift inequality gives at every step below `N`

\[
\begin{aligned}
\frac34G.\mathrm{slopeConstant}
  \log((a.S.\mathrm{block}(m)).\mathrm{val})
&\le(t(m+1)).\mathrm{beta}-(t(m)).\mathrm{beta}\\
&\le\frac54G.\mathrm{slopeConstant}
  \log((a.S.\mathrm{block}(m)).\mathrm{val}).
\end{aligned}
\]

Adding these inequalities from `0` to `m-1`, with the actual level-zero interval, proves

\[
\boxed{
\frac34a.\mathrm{clock.hatBeta}(m)
\le(t(m)).\mathrm{beta}
\le\frac54a.\mathrm{clock.hatBeta}(m),\qquad m\le N.
}
\]

This is `deep_margin`. It uses the paid `Drifting a` hypothesis and applies to every such competing trial; it does not need a particular choice among the successful parameters. [Exact interior-margin theorem][arc]

## 5. Accumulate every drift error with uniform cutoff and volume quantifiers

In `Shoot.trajectory`, `H` is the selected history and the source defines the finite accumulated cost recursively. Expanding its recursion gives

\[
\mathrm{\beta Cost}(H.\mathrm{levels},m)
=\sum_{i=0}^{m-1}(H.\mathrm{levels.params}(i+1)).\mathrm{drift},
\qquad \mathrm{\beta Cost}(H.\mathrm{levels},0)=0.
\]

The source identifier is `βCost`. The sum is empty at `m=0`. Because the coarse coupling equals the common reference value, the initial error is zero. For every `N,p` and every `m≤N`, telescope the entire recurrence:

\[
\begin{aligned}
&H.\beta(N,p,m)-H.\mathrm{levels.clock.hatBeta}(m)\\
&=\sum_{i=0}^{m-1}
\Bigl[H.\beta(N,p,i+1)-H.\beta(N,p,i)
 -G.\mathrm{slopeConstant}\log((H.S.\mathrm{block}(i)).\mathrm{val})\Bigr].
\end{aligned}
\]

The full triangle inequality yields

\[
\left|H.\beta(N,p,m)-H.\mathrm{levels.clock.hatBeta}(m)\right|
\le\sum_{i=0}^{m-1}
 (H.\mathrm{levels.params}(i+1)).\mathrm{drift}
=\mathrm{\beta Cost}(H.\mathrm{levels},m).
\]

The same finite sum bounds every cutoff `N ≥ m` and every period `p`. [Complete accumulation proof][race]

`Calendar.adm` gives `H.levels.clock.J(i) ≥ 4`, so the following reciprocal
is always well defined. The stronger calendar condition is

\[
\frac{(H.\mathrm{levels.params}(i+1)).\mathrm{drift}}
 {\log((H.S.\mathrm{block}(i)).\mathrm{val})}
\le\frac1{(H.\mathrm{levels.clock.J}(i+1))^2},
\qquad H.\mathrm{levels.clock.J}(i)\longrightarrow+\infty.
\]

Fix `ε>0`. Choose the source's index `j` so that, for every `i ≥ j`, the right side is at most `ε/2`. Multiplication by the positive logarithmic increment and summation give, for `m ≥ j`,

\[
\begin{aligned}
\mathrm{\beta Cost}(H.\mathrm{levels},m)
&=\mathrm{\beta Cost}(H.\mathrm{levels},j)
 +\sum_{i=j}^{m-1}(H.\mathrm{levels.params}(i+1)).\mathrm{drift}\\
&\le\mathrm{\beta Cost}(H.\mathrm{levels},j)
 +\frac\varepsilon2\sum_{i=j}^{m-1}
  \log((H.S.\mathrm{block}(i)).\mathrm{val})\\
&=\mathrm{\beta Cost}(H.\mathrm{levels},j)
 +\frac\varepsilon2
   \bigl(H.S.\mathrm{scale}(m)-H.S.\mathrm{scale}(j)\bigr).
\end{aligned}
\]

Since `H.S.scale(m)` tends to infinity, choose `m` large enough that

\[
\mathrm{\beta Cost}(H.\mathrm{levels},j)
\le\frac\varepsilon2H.S.\mathrm{scale}(m).
\]

The scale is nonnegative at `j`, so altogether

\[
\begin{aligned}
\left|H.\beta(N,p,m)-H.\mathrm{levels.clock.hatBeta}(m)\right|
&\le\frac\varepsilon2H.S.\mathrm{scale}(m)
 +\frac\varepsilon2
  \bigl(H.S.\mathrm{scale}(m)-H.S.\mathrm{scale}(j)\bigr)\\
&\le\varepsilon H.S.\mathrm{scale}(m).
\end{aligned}
\]

Both thresholds were selected before `N,p`. This proves the complete source statement

\[
\boxed{
\forall\varepsilon>0\ \exists m_0\ \forall m\ge m_0\ \forall N,p,\qquad
m\le N\Longrightarrow
\left|H.\beta(N,p,m)-H.\mathrm{levels.clock.hatBeta}(m)\right|
\le\varepsilon H.S.\mathrm{scale}(m).
}
\]

No summability of the drift sequence is required. The proof controls its accumulated size relative to the accumulated logarithmic scale. It does not assert a bounded accumulated error.

## 6. The actual coefficient and the actual bare endpoint

For the source family `C` with its proved `C.Makes` property, put `H = C.path`. `YM.Pert.Asymptotics.zeroUp_bound` in `RawAxis.lean` removes the fixed reference offset. Apply the previous estimate with `ε/4`, and choose `m` still larger so that

\[
C.S.\mathrm{scale}(m)
\ge\frac{4(|C.\mathrm{path.levels.clock.bar}|+1)}\varepsilon>0.
\]

Then for all `N≥m` and all `p`,

\[
\begin{aligned}
\left|\frac{C.\mathrm{path}.\beta(N,p,m)}{C.S.\mathrm{scale}(m)}
      -G.\mathrm{slopeConstant}\right|
&\le\frac\varepsilon4
 +\frac{|C.\mathrm{path.levels.clock.bar}|}{C.S.\mathrm{scale}(m)}\\
&<\frac\varepsilon4+\frac\varepsilon4
=\frac\varepsilon2<\varepsilon.
\end{aligned}
\]

The source normalizations are

\[
b_0(G)=\frac{11G.\mathrm{casimir}}{48\pi^2},
\qquad
G.\mathrm{slopeConstant}=2b_0(G)
=\frac{11G.\mathrm{casimir}}{24\pi^2},
\qquad
C.S.\mathrm{scale}(m)=\log((C.S.a(m))^{-1}).
\]

Therefore, including the top/bare specialization `m=N`,

\[
\forall\varepsilon>0\ \exists N_0\ \forall N\ge N_0\ \forall p,\qquad
\left|\frac{C.\mathrm{beta}(N,p)}{\log((C.S.a(N))^{-1})}
 -\frac{11G.\mathrm{casimir}}{24\pi^2}\right|<\varepsilon.
\]

This is a statement about the actual selected bare action coefficient. It follows from the exact physical transfer receipts and the common coarse calibration, not merely from the definition of the reference line `hatBeta`. [Source coefficient and proof][raw-axis]

For `SU(2)` in the source's normalized color metric, `G.casimir = 8`. Thus the coefficient is exactly

\[
\frac{11\cdot8}{24\pi^2}=\frac{11}{3\pi^2}.
\]

At every `N,p`, `C.beta(N,p)/4` is the conventional inverse squared Wilson coupling. Dividing the exact source coefficient by `4` gives

\[
\lim_{N\to\infty}
\frac{C.\mathrm{beta}(N,p)/4}{\log((C.S.a(N))^{-1})}
=\frac{11}{12\pi^2},
\]

where the preceding quantified inequality, applied with `4ε` before division, makes the convergence uniform in `p`. This conventional normalization and the normalized color computation are detailed in [the foundational calculation](../foundational_derivations.md).

## 7. The remaining analytic supplier is identifiable

The interval construction assumes an actual `Recipe.Issues`, and the leading-law calculation assumes the actual one-step drift estimate. `FullVolume.enroll` fills the recipe from `Graces.hops` and `Mallow.faces`; `rodB` retains the strengthened physical and source contracts of its same history. The supplier-chain note follows that choice to `Independent.constructionRun` and the final family.

This note reconstructs the topological interval argument, its numerical margins, the complete finite error sum and the uniform limit quantifiers. It does not replace the nonlinear activity estimates, the one-loop calculation supplying the drift coefficient, the resource-delay construction that supplies `Fits`, or the later comparison showing convergence of renormalized insertions. These are distinct proof obligations with distinct source suppliers.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[criteria]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Criteria.lean
[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
[schedule]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean
[reach]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Reach.lean
[arc]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Arc.lean
[rods]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Rods.lean
[stage-rods]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Stage/Rods.lean
[race]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Race.lean
[raw-axis]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pert/Asymptotics/RawAxis.lean
