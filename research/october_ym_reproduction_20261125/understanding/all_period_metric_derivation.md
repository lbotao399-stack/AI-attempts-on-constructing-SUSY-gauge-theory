# The full metric at every period

Status: reconstruction of the indicated source proof bodies and exact numerical identities. This note does not report a Lean execution or verification of every transitive analytic supplier.

Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028`; original archive `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Declaration identities, whole-file hashes, archive comparisons, and inspection scope are recorded in `all_period_metric_source_registry.json`.

## 1. The actual output and its quantifiers

The active supplier is `YM.Next.Free.strong_bed` in [UVExtension/Free/Theater.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Free/Theater.lean). Its actual consumer chain is `UVExtension.Case.sailsV → UVExtension.Free.profiles → Next.Free.strong_pledges → Next.Free.strong_bed`. `FullVolume/Train/Wheels.lean: strongBottom` is a companion construction; it is not this caller.

The source parameters are penalty `k`, nonnegative inverse-metric correction `l`, and smoothing index `j`. `Train j` contains every finite blocking history beginning at `j`. Each hop uses an odd block side at least \(3\), with \(j\le P.J\le j+1\). There is no bound on history length or the product of its block sides. `Side` is the type of positive natural numbers.

The theorem states

\[
\begin{aligned}
&k>0,\quad l\ge0,\quad j\ge4\\
&\Longrightarrow
\exists\gamma,\sigma,v,C>0,\
\forall A:\mathrm{RG.Clip},\ A.\mathrm{direct}\le\gamma,\
\forall R:\mathrm{Train}\,j,\ \exists M:\mathrm{Bed},\\
&\quad
\mathrm{Defined}\ k\ l\ R\ M
\land\mathrm{regularRoot}\ M
\land M.\mathrm{covered}\ \sigma\ C\\
&\quad\land
\bigl(\forall n:\mathrm{Side},\
 \mathrm{Floor}\ M\ A\ n\ v\ C\bigr)
\land
\bigl(\forall n:\mathrm{Side},\ \forall G:\mathrm{Gauge},\
 \mathrm{Bid.Sworn}\ M\ n\ G\bigr)\\
&\quad\land
\bigl(R=\mathrm{Train.top}\,j
 \Longrightarrow\forall n:\mathrm{Side},\
 M.\mathrm{diagonal.acts}\ n=1\bigr).
\end{aligned}
\]

The four constants precede the clip, the whole history, every period, and the gauge group. The same `Bed` works for every \(n\), including \(n=1\).

The native two-form label type is `TypeFace 2`, and `Body 2 n` is the complete finite-torus two-form index type. A `Row` is a real convolution row on the integer cover. `R.read p` is its complex Fourier symbol; `R.acts n` is its actual periodization. The convention is \(R[y-x]\), with positive Fourier exponential. `R.strip σ C` is the exponentially weighted, absolutely summable coefficient bound: for every pair of native row labels,

\[
\sum_{x:\mathrm{Cover}}
 \exp\!\bigl(\sigma\,\mathrm{Laurent.size}\,x\bigr)
 \lvert R\,i\,j\,x\rvert
\le C,\qquad
\mathrm{Laurent.size}\,x=\sum_{a:\mathrm{Axis}}\lvert x\,a\rvert.
\]

Summability is part of `Width`. `Bed.covered` supplies this bound for all five rows: `diagonal`, `metric`, `inverse`, `roots`, and `dual_diag`.

The seven fields of `Floor` in [PREC/Stacks.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean) are exactly

\[
\begin{aligned}
M.\mathrm{diagonal.acts}\,n\;
M.\mathrm{dual\_diag.acts}\,n&=1,\\
M.\mathrm{metric.acts}\,n\;
M.\mathrm{inverse.acts}\,n&=1,\\
(M.\mathrm{full}\ A\ n)^{\mathsf T}
 (M.\mathrm{full}\ A\ n)&=M.\mathrm{metric.acts}\,n,\\
M.\mathrm{metric.read}\,0&=1,\\
M.\mathrm{metric.acts}\,n\;d\,1\,n
 &=M.\mathrm{diagonal.acts}\,n\;d\,1\,n,\\
(M.\mathrm{metric.acts}\,n)^{\mathsf T}
 &=M.\mathrm{metric.acts}\,n,\qquad
(M.\mathrm{diagonal.acts}\,n)^{\mathsf T}
 =M.\mathrm{diagonal.acts}\,n,\\
\mathrm{Numeric}(M.\mathrm{metric.acts}\,n)\ v\ C
&\land
\mathrm{Numeric}(M.\mathrm{diagonal.acts}\,n)\ v\ C.
\end{aligned}
\]

Here \(d\,r\,n\) is the source exterior derivative on the full \(r\)-form space. `Numeric H v C` means

\[
\forall x,\qquad
v\,\mathrm{dotProduct}\,x\,x
\le \mathrm{dotProduct}\,x\,(H*_{\!v}x)
\le C\,\mathrm{dotProduct}\,x\,x.
\]

These are counting-measure forms. The type `Floor` itself does not assert \(v>0\); `strong_bed` supplies it, and `MapPrices.eta_pos` preserves it.

## 2. The regular symbols, including harmonic momentum

The following are the actual definitions in [Train.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Train.lean), [Feed.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Feed.lean), [Bend.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Bend.lean), and [Heart.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Heart.lean). In this section \(v\) is the history `v : Train j`, not the numerical lower bound in section 1.

`v.mass` is \(1\) at `top` and \(P.L\cdot v.\mathrm{mass}\) at a hop. The full cumulative filter is

\[
\begin{aligned}
\mathrm{area}\ L\ p&=\prod_{a:\mathrm{Axis}}\mathrm{plank}\ L\ (p\,a),\\
v.\mathrm{smooth}\ p
 &=\bigl(\mathrm{area}\ v.\mathrm{mass}\ p\bigr)^j
   v.\mathrm{extra}\ p,\\
(\mathrm{Train.top}\,j).\mathrm{extra}\ p&=1,\\
(\mathrm{Train.hop}\ P\ h\ h'\ v).\mathrm{extra}\ p
 &=\bigl(\mathrm{area}\ (P.L\cdot v.\mathrm{mass})\ p
      \bigr)^{P.J-j}\,v.\mathrm{extra}\ p.
\end{aligned}
\]

`yen f p = f p * f (-p)`; `narrow M p = M.val⁻¹ • p`; `aliasAt p i` enumerates every finite alias. The propagated covariance retains all aliases and every earlier noise:

\[
\begin{aligned}
v.\mathrm{drive}\ a\ p
 &=v.\mathrm{smooth}\ p\,
   \mathrm{rail}\ v.\mathrm{mass}\ (p\,a),\\
\mathrm{feed}\ v\ a\ f\ p
 &=\bigl((v.\mathrm{mass.val})^2\bigr)^{-1}
 \sum_{i:\mathrm{Site}\,v.\mathrm{mass}}
  \mathrm{yen}(v.\mathrm{drive}\ a)(\mathrm{aliasAt}\ p\ i)\,
  f(\mathrm{aliasAt}\ p\ i),\\
\mathrm{Train.nozzle}(\mathrm{Train.top}\,j)&=[],\\
\mathrm{Train.nozzle}(\mathrm{Train.hop}\ P\ h\ h'\ v)
 &=(\mathrm{Train.top}\,j)::
   \mathrm{List.map}(\mathrm{Train.hop}\ P\ h\ h')\,
      v.\mathrm{nozzle},\\
v.\mathrm{levelNoise}\ a\ p
 &=\sum_{w\ {\rm in}\ v.\mathrm{nozzle}}
       \mathrm{feed}\ w\ a\ (\lambda p,1)\ p,\\
\mathrm{levelD}\ k\ v\ a\ p
 &=\mathrm{feed}\ v\ a\bigl(\lambda p,
       (\mathrm{divisor}\ 1\ p)^{-1}\bigr)\ p
   +k^{-1}v.\mathrm{levelNoise}\ a\ p.
\end{aligned}
\]

The sum over `nozzle` is a list sum and retains multiplicities. `levelD` is used for matching away from its poles. The regular symbols defining the actual metric are

\[
\begin{aligned}
v.\mathrm{lid}\ a\ p
 &=\mathrm{yen}(v.\mathrm{drive}\ a)(\mathrm{narrow}\ v.\mathrm{mass}\ p),\\
v.\mathrm{high}\ a\ p
 &=\sum_{i\in\mathrm{Finset.univ.erase}\,0}
 \mathrm{yen}(v.\mathrm{drive}\ a)(\mathrm{aliasAt}\ p\ i)\,
 (\mathrm{blow}\ 1\ p\ i)^{-1},\\
\mathrm{drain}\ k\ v\ a\ p
 &=v.\mathrm{high}\ a\ p+k^{-1}v.\mathrm{levelNoise}\ a\ p,\\
\mathrm{bulb}\ k\ v\ p\ a
 &=v.\mathrm{lid}\ a\ p+
   \mathrm{divisor}\ v.\mathrm{mass}\ p\,
   \mathrm{drain}\ k\ v\ a\ p,\\
v.\mathrm{halo}\ p
 &=\mathrm{yen}(v.\mathrm{smooth})
      (\mathrm{narrow}\ v.\mathrm{mass}\ p),\\
\mathrm{bend}\ k\ v\ p
 &=(v.\mathrm{halo}\ p)^{-1}
   -\sum_{a:\mathrm{Axis}}
    \frac{\mathrm{jewel}\ 1\ p\ a\,
          \mathrm{drain}\ k\ v\ a\ p}
         {v.\mathrm{lid}\ a\ p\,
          \mathrm{bulb}\ k\ v\ p\ a}.
\end{aligned}
\]

`jewel M p a` is `seedQ M p a * seedQ M (-p) a`, and `divisor M p` is its sum over the four axes. `mask 2` is the source exterior-square matrix of a diagonal multiplier, acting on the complete two-form space. Its exact identities are
\(\mathrm{mask}\,2\,1=1\),
\(\mathrm{mask}\,2\,q\;\mathrm{mask}\,2\,(q^{-1})=1\) when all multipliers are nonzero, and
\(\mathrm{mask}\,2\,(c\,q)=c^2\,\mathrm{mask}\,2\,q\).
No field expansion is required.

In the following formulas \(\boldsymbol{\cdot}\) denotes the source scalar multiplication `•` of a whole matrix:

\[
\begin{aligned}
\mathrm{vault}\ k\ v\ p
 &=\mathrm{bend}\ k\ v\ p\ \boldsymbol{\cdot}\
     \mathrm{mask}\,2\,(\mathrm{bulb}\ k\ v\ p),\\
\mathrm{pulse}\ k\ v\ p
 &=(\mathrm{bend}\ k\ v\ p)^{-1}\ \boldsymbol{\cdot}\
     \mathrm{mask}\,2\,
      \bigl(\lambda a,(\mathrm{bulb}\ k\ v\ p\ a)^{-1}\bigr),\\
\mathrm{pink}\ k\ v&=\mathrm{record}(\mathrm{pulse}\ k\ v),\\
\mathrm{blue}\ k\ v&=\mathrm{record}(\mathrm{vault}\ k\ v).
\end{aligned}
\]

Here `zone = π/4`, and `realCube zone` is the set of real momenta with absolute coordinate values strictly below \(\pi+\pi/4\). On this cube, `reserve_link` proves that `halo` and every `lid` are nonzero. `bulb_cost` and `bulb_growth` give nonnegative real values and
\[
0<\lvert v.\mathrm{lid}\ a\ p\rvert
\le\lvert\mathrm{bulb}\ k\ v\ p\ a\rvert.
\]

The exact scalar cancellation in `lift_bend` is

\[
\begin{aligned}
&\mathrm{jewel}\ v.\mathrm{mass}\ p\ i\,
       (v.\mathrm{halo}\ p)^{-1}
-\mathrm{divisor}\ v.\mathrm{mass}\ p\,
 \frac{\mathrm{jewel}\ 1\ p\ i\,
       \mathrm{drain}\ k\ v\ i\ p}
      {v.\mathrm{lid}\ i\ p\,\mathrm{bulb}\ k\ v\ p\ i}\\
&=\frac{\mathrm{jewel}\ 1\ p\ i}{v.\mathrm{lid}\ i\ p}
  \left(
   1-\frac{\mathrm{divisor}\ v.\mathrm{mass}\ p\,
           \mathrm{drain}\ k\ v\ i\ p}
          {\mathrm{bulb}\ k\ v\ p\ i}
  \right)\\
&=\frac{\mathrm{jewel}\ 1\ p\ i}{v.\mathrm{lid}\ i\ p}
  \frac{v.\mathrm{lid}\ i\ p}{\mathrm{bulb}\ k\ v\ p\ i}
 =\frac{\mathrm{jewel}\ 1\ p\ i}{\mathrm{bulb}\ k\ v\ p\ i}.
\end{aligned}
\]

The first equality uses `price_sources`:
\[
\mathrm{jewel}\ 1\ p\ i\;v.\mathrm{halo}\ p
=\mathrm{jewel}\ v.\mathrm{mass}\ p\ i\;v.\mathrm{lid}\ i\ p.
\]
Summing gives, including \(p=0\),
\[
\mathrm{divisor}\ v.\mathrm{mass}\ p\,
\mathrm{bend}\ k\ v\ p
=\sum_i\frac{\mathrm{jewel}\ 1\ p\ i}
                  {\mathrm{bulb}\ k\ v\ p\ i}.
\]

The positive source constants `meter.low` and `meter.high` bound `divisor` on real momentum; `lengthSq p` is its squared Euclidean length. For \(p\ne0\), \(C>0\), and
\(\lvert\mathrm{bulb}\ k\ v\ p\ i\rvert\le C\) for every \(i\), `bend_strength` gives

\[
\begin{aligned}
\mathrm{meter.low}^2\,\mathrm{lengthSq}\,p
&\le\sum_i(\mathrm{jewel}\ 1\ p\ i).\mathrm{re}\\
&\le C\sum_i
 \left(\frac{\mathrm{jewel}\ 1\ p\ i}
              {\mathrm{bulb}\ k\ v\ p\ i}\right).\mathrm{re}\\
&=C\,(\mathrm{divisor}\ v.\mathrm{mass}\ p).\mathrm{re}\,
      (\mathrm{bend}\ k\ v\ p).\mathrm{re}\\
&\le C\,\mathrm{meter.high}^2\,\mathrm{lengthSq}\,p\,
      (\mathrm{bend}\ k\ v\ p).\mathrm{re}.
\end{aligned}
\]

Canceling the strictly positive `lengthSq p` proves the lower bound. At \(p=0\), the actual regular definitions give
\[
v.\mathrm{halo}\,0=1,\qquad
\mathrm{bulb}\ k\ v\ 0\ a=1,\qquad
\mathrm{bend}\ k\ v\ 0=1.
\]
Hence on the whole real cube
\[
0<\min\left(1,\frac{\mathrm{meter.low}^2}
                    {C\,\mathrm{meter.high}^2}\right)
\le\lvert\mathrm{bend}\ k\ v\ p\rvert,
\]
\[
\mathrm{pulse}\ k\ v\ p\;
\mathrm{vault}\ k\ v\ p
=\mathrm{vault}\ k\ v\ p\;
\mathrm{pulse}\ k\ v\ p=1,\qquad
\mathrm{pulse}\ k\ v\ 0=\mathrm{vault}\ k\ v\ 0=1.
\]

The harmonic values follow from the regular formula. Here `rho k v p` is the source sum \(\sum_a\mathrm{jewel}\ 1\ p\ a/\mathrm{levelD}\ k\ v\ a\ p\). The singular matching formulas are used only for \(p\ne0\):
\[
\mathrm{levelD}\ k\ v\ a\ p
=\frac{\mathrm{bulb}\ k\ v\ p\ a}
       {\mathrm{divisor}\ v.\mathrm{mass}\ p},
\qquad
\mathrm{rho}\ k\ v\ p
=(\mathrm{divisor}\ v.\mathrm{mass}\ p)^2
  \mathrm{bend}\ k\ v\ p.
\]

## 3. Why the bounds do not grow with history length

[Reserve.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Reserve.lean) uses
\[
\mathrm{tapMoney}\ l
=\sum_{v\ {\rm in}\ l}\bigl((v.\mathrm{mass.val})^2\bigr)^{-1}.
\]
`hopMoney` is exact:
\[
\mathrm{tapMoney}\bigl(\mathrm{List.map}
 (\mathrm{Train.hop}\ P\ h\ h')\ l\bigr)
=((P.L.\mathrm{val})^2)^{-1}\mathrm{tapMoney}\ l.
\]

At `top` the noise list is empty. At a hop, `tap_safe` gives
\[
\begin{aligned}
\mathrm{tapMoney}
 ((\mathrm{Train.hop}\ P\ h\ h'\ v).\mathrm{nozzle})
 &=1+((P.L.\mathrm{val})^2)^{-1}
       \mathrm{tapMoney}\ v.\mathrm{nozzle}\\
 &\le1+\frac{2}{(P.L.\mathrm{val})^2}
 \le1+\frac29=\frac{11}{9}\le2.
\end{aligned}
\]
The theorem exports \(2\). `feed_budget` first supplies a common holomorphic bound with weight \(((v.\mathrm{mass.val})^2)^{-1}\). Summing the full noise list costs \(2C\) when this feed bound costs \(C\); this is `noise_budget`.

The predicates in [Moderate.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Moderate.lean) retain their family order:
\[
\begin{aligned}
\mathrm{Moderate}\ w\ f
&:\ \exists\eta,C>0,\ \forall i,\
 f\,i\text{ holomorphic on }\mathrm{cube}\,\eta,\
 \forall p\in\mathrm{cube}\,\eta,\
 |f\,i\,p|\le C\,w\,i,\\
\mathrm{Firm}\ w\ f
&:\ \exists\theta,c>0,\ \forall i,\
 \forall p\in\mathrm{realCube}\,\theta,\
 c\,w\,i\le|f\,i\,p|.
\end{aligned}
\]
`cube η` has imaginary bounds \(<\eta\) and real bounds \(<\pi+\eta\); `realCube θ` contains the corresponding real momenta.

The reciprocal step is quantitative. With these witnesses, `Moderate.kept` chooses
\[
r=\min\left(\frac{\eta}{4},
       \min\left(\theta,\frac{c\eta}{8C}\right)\right)>0.
\]
For \(p\in\mathrm{cube}\,r\), its source local `y = rpart p` satisfies \(\mathrm{dist}(p,y)\le r\). The ball of radius \(\eta/2\) about \(y\) lies in `cube η`. The holomorphic estimate gives
\[
\begin{aligned}
\mathrm{dist}(f\,i\,p,f\,i\,y)
&\le\frac{2C\,w\,i}{\eta/2}\frac{c\eta}{8C}
 =\frac c2\,w\,i,\\
|f\,i\,p|
&\ge |f\,i\,y|-\mathrm{dist}(f\,i\,p,f\,i\,y)
 \ge\frac c2\,w\,i.
\end{aligned}
\]
For \(w\,i>0\), inversion is holomorphic on the narrowed cube and
\[
|(f\,i\,p)^{-1}|\le\frac2c\,(w\,i)^{-1}.
\]
This supplies the reciprocals in `heart_budget` and the determinant reciprocal for the full matrix inverse.

Given witnesses \(\theta,C\) for `Moderate` and \(\eta>0\) for periodic overlap, `tapes_sound` sets
\[
s=\min(\theta,\eta),\quad b=s/3,\quad
B=\left(2\frac{1+b}{b}\right)^4.
\]
The exported real coefficient row has `Width b (C * B * w i)`. `tapes_read`, `record_eq`, and `heart_true` identify its symbol with the regular symbol on the real fundamental cube; periodicity supplies every real momentum.

`heart_heats` obtains positive real bands for both rows from their common coefficient budget and mutual inverse identity. In `safe_lower_gives` the upper band is
\[
(\mathrm{countCeil}\ m)^2\,C,\qquad
\mathrm{countCeil}\ m=\mathrm{Fintype.card}\ m+1.
\]
The native type \(m\) is fixed; this factor is not a finite-torus site count. The common positive lower bound in `heart_heats` is \(C^{-1}\), with \(C>0\) its `heart_banked` coefficient price.

The all-history filter and alias bounds enter through `smooth_cost`, `smooth_lower`, `decay_cost`, `blow_control`, and `blow_firm`. Their contracts are retained in the registry; their deeper proofs remain the upstream analytic frontier of this section.

## 4. Full inversion before periodization

`Funds R v A` in [Bid/Craft.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Craft.lean) is a Hermitian bound on `R.read p` for every real momentum \(p\), tested against every full complex vector. The source functions
\[
\mathrm{sqLength}\,x
=\mathrm{Re}\,\mathrm{dotProduct}(\mathrm{star}\,x)\,x,\qquad
\mathrm{pairingRe}\ X\ x\ y
=\mathrm{Re}\,\mathrm{dotProduct}(\mathrm{star}\,x)(X*_{\!v}y)
\]
make it
\[
v\,\mathrm{sqLength}\,x
\le\mathrm{pairingRe}(R.\mathrm{read}\,p)\,x\,x
\le A\,\mathrm{sqLength}\,x.
\]

`Warm` in [Warm.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Warm.lean) contains a common exponential row bound and
\[
\exists v,C>0,\qquad\forall i,\ \mathrm{Funds}(f\,i)\ v\ C.
\]

`Band X v A` is the preceding pair of quadratic bounds for a single matrix; \(\dagger\) denotes conjugate transpose. For a Hermitian full matrix \(X\) on the fixed native type \(m\), `band_bill` applies the spectral theorem to the entire matrix. From `Band X v A` with \(v,A>0\), it proves
\[
v^{\mathrm{Fintype.card}\,m}\le|\det X|,\qquad
(X^{-1})^\dagger=X^{-1},
\]
\[
A^{-1}\,\mathrm{sqLength}\,x
\le\mathrm{pairingRe}(X^{-1})\,x\,x
\le v^{-1}\,\mathrm{sqLength}\,x.
\]
The determinant bound multiplies the positive lower spectral bounds; inversion replaces every positive spectral value by its reciprocal.

`heated` defines
\[
\mathrm{oppositeRow}\,A
=\mathrm{record}\bigl(\lambda p,(A.\mathrm{read}\,p)^{-1}\bigr).
\]
`Pay.determinant` and `Pay.adj` provide common holomorphic budgets for the determinant and adjugate. The determinant lower bound and `Moderate.inv` give the common complex collar. The exact formula is
\[
X^{-1}=(\det X)^{-1}\,\boldsymbol{\cdot}\,\mathrm{adjugate}\,X.
\]
`record_eq` identifies the same inverse at every real momentum. `heated` yields
\[
\begin{aligned}
&\mathrm{Warm}\bigl(\lambda i,
   \mathrm{oppositeRow}(A\,i)\bigr),\\
&\forall i,\ \forall p,\ \mathrm{star}\,p=p
 \Longrightarrow
 (\mathrm{oppositeRow}(A\,i)).\mathrm{read}\,p
 =((A\,i).\mathrm{read}\,p)^{-1},\\
&\forall i,\ \forall n:\mathrm{Side},\
 (\mathrm{oppositeRow}(A\,i)).\mathrm{acts}\,n\,
 (A\,i).\mathrm{acts}\,n=1.
\end{aligned}
\]
The inverse band is exactly \([C^{-1},v^{-1}]\) for input band \([v,C]\). The period identity follows from equality of complete symbols and absolute row summability.

## 5. Exact counting-measure transfer to every finite period

This is the calculation in `obey_band`, [Hall.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Hall.lean). Its source local bindings are
\[
\begin{aligned}
L\,p&=R.\mathrm{read}(\mathrm{mon}\,p),&
k&=(n.\mathrm{val})^4>0,\\
F&=\mathrm{rotations}\ n\ m,&
x'&=\text{the complexification of the complete real vector }x,\\
A'&=\mathrm{approached}(R.\mathrm{acts}\,n),&
y&=((k^{-1}:\mathbb C)\,\boldsymbol{\cdot}\,F^\dagger)*_{\!v}x'.
\end{aligned}
\]
Here \(k\) is the local torus volume, not the penalty in sections 1–4. `fiber L` is the full direct-sum Fourier multiplier, retaining every momentum and native label.

`rotations_crew` and `circulant` give
\[
FF^\dagger=F^\dagger F=k\,1,\qquad
F*_{\!v}y=x',\qquad
A'*_{\!v}x'=F*_{\!v}(\mathrm{fiber}\,L*_{\!v}y).
\]
Thus the exact counting normalization is
\[
\begin{aligned}
\mathrm{dotProduct}\,x\,x
 &=k\,\mathrm{sqLength}\,y,\\
\mathrm{dotProduct}\,x\,(R.\mathrm{acts}\,n*_{\!v}x)
 &=k\,\mathrm{pairingRe}(\mathrm{fiber}\,L)\,y\,y.
\end{aligned}
\]

`bands_ensemble` preserves the same lower and upper bounds on the full multiplier. Hence
\[
\begin{aligned}
v\,\mathrm{dotProduct}\,x\,x
 &=k\,v\,\mathrm{sqLength}\,y\\
 &\le k\,\mathrm{pairingRe}(\mathrm{fiber}\,L)\,y\,y\\
 &=\mathrm{dotProduct}\,x\,(R.\mathrm{acts}\,n*_{\!v}x)\\
 &\le k\,A\,\mathrm{sqLength}\,y
 =A\,\mathrm{dotProduct}\,x\,x.
\end{aligned}
\]

`Whole R` means that \(R\) has some positive strip width and finite price. Together with `Funds R v A`, it supplies `Numeric (R.acts n) v A` with the same constants. Hermiticity of the complete symbol gives real symmetry of `R.acts n`. No oddness, minimum-size, or asymptotic-sequence hypothesis on \(n\) occurs.

## 6. The inverse-metric correction and its exact conservation law

[Amend.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Amend.lean) defines
\[
\begin{aligned}
\mathrm{drawer}\ k\ v
 &=\mathrm{composeRows}(\mathrm{cobound}\,2)(\mathrm{blue}\ k\ v),\\
\mathrm{pledge}\ k\ l\ v
 &=\mathrm{blue}\ k\ v+
    l\,\boldsymbol{\cdot}\,
    (\mathrm{drawer}\ k\ v)^{\mathsf T}
       (\mathrm{drawer}\ k\ v),\\
\mathrm{amend}\ k\ l\ v
 &=\mathrm{oppositeRow}(\mathrm{pledge}\ k\ l\ v),\\
\mathrm{bail}\ k\ l\ v
 &=1+l\,\boldsymbol{\cdot}\,
     (\mathrm{drawer}\ k\ v)(\mathrm{cobound}\,2)^{\mathsf T},\\
\mathrm{treble}\ k\ l\ v
 &=\mathrm{oppositeRow}(\mathrm{bail}\ k\ l\ v).
\end{aligned}
\]
Products and transposes here are `composeRows` and `transRows`, becoming ordinary matrix products and adjoints on real-momentum reads.

The positivity calculations in `pledge_warm` and `bail_warm` retain every argument. With source locals \(B=\mathrm{blue}\ k\ (v\,i)\), \(X=\mathrm{drawer}\ k\ (v\,i)\), and lower band \(a>0\),
\[
\begin{aligned}
\mathrm{pairingRe}((\mathrm{pledge}\ k\ l\ (v\,i)).\mathrm{read}\,p)\ x\ x
&=\mathrm{pairingRe}(B.\mathrm{read}\,p)\ x\ x
  +l\,\mathrm{sqLength}(X.\mathrm{read}\,p*_{\!v}x)\\
&\ge a\,\mathrm{sqLength}\,x.
\end{aligned}
\]
For source locals \(S=(\mathrm{blue}\ k\ (v\,i)).\mathrm{read}\,p\) and \(W=(\mathrm{cobound}\,2).\mathrm{read}\,p\),
\[
\begin{aligned}
\mathrm{pairingRe}((\mathrm{bail}\ k\ l\ (v\,i)).\mathrm{read}\,p)\ x\ x
&=\mathrm{sqLength}\,x+
 l\,\mathrm{pairingRe}\,S\,(W^\dagger*_{\!v}x)(W^\dagger*_{\!v}x)\\
&\ge\mathrm{sqLength}\,x.
\end{aligned}
\]
`safe_lower_gives` supplies upper bands from the full row budgets; `heated` supplies both inverse rows. This is `insurance`.

For a fixed \(v\) and arbitrary \(n\), `obligations` uses these exact local names:
\[
\begin{aligned}
B&=(\mathrm{blue}\ k\ v).\mathrm{acts}\,n,&
H&=(\mathrm{pink}\ k\ v).\mathrm{acts}\,n,&
X&=d\,2\,n\;B,\\
G&=(\mathrm{amend}\ k\ l\ v).\mathrm{acts}\,n,&
A&=(\mathrm{pledge}\ k\ l\ v).\mathrm{acts}\,n,&
D&=(\mathrm{treble}\ k\ l\ v).\mathrm{acts}\,n.
\end{aligned}
\]
The complete matrices satisfy
\[
HB=BH=1,\quad GA=AG=1,\quad
A=B+l\,X^{\mathsf T}X,\quad
G^{\mathsf T}=G,\quad D^{\mathsf T}=D.
\]

The conservation calculation is
\[
\begin{aligned}
XH\,d\,1\,n
 &=d\,2\,n\;BH\,d\,1\,n
 =d\,2\,n\;d\,1\,n=0,\\
AH\,d\,1\,n
 &=BH\,d\,1\,n+
   l\,X^{\mathsf T}(XH\,d\,1\,n)
 =d\,1\,n,\\
G\,d\,1\,n
 &=G(AH\,d\,1\,n)
 =(GA)H\,d\,1\,n
 =H\,d\,1\,n.
\end{aligned}
\]
The source local \(R=1+l\,X(d\,2\,n)^{\mathsf T}\) also satisfies
\[
DR=1,\qquad RX=d\,2\,n\;A,
\]
and therefore
\[
XG=(DR)XG=D(RX)G=D\,d\,2\,n\;AG=D\,d\,2\,n.
\]

At zero momentum `forced_amend` computes
\[
(\mathrm{blue}\ k\ v).\mathrm{read}\,0=1,\qquad
(\mathrm{drawer}\ k\ v).\mathrm{read}\,0=0,
\]
\[
(\mathrm{pledge}\ k\ l\ v).\mathrm{read}\,0
=1+l\,0^\dagger0=1,\qquad
(\mathrm{amend}\ k\ l\ v).\mathrm{read}\,0=1^{-1}=1.
\]
The potential precision is exactly conserved:
\[
(d\,1\,n)^{\mathsf T}G\,d\,1\,n
=(d\,1\,n)^{\mathsf T}H\,d\,1\,n.
\]

This is used in `sworn_metric`. Its exact `Sworn` conclusion is
\[
\forall s:\mathrm{Signed},\ \forall a,b:\mathrm{Dir}\ G\ n,\quad
\mathrm{gaugeFiscal}\ M\ (\mathrm{pulled}\ a\ s)(\mathrm{pulled}\ b\ s)
=\mathrm{gaugeFiscal}\ M\ a\ b.
\]
It concerns the full color-valued potential quadratic form and retains both complete physical arguments. Here `Dir G n` denotes the source gauge-potential field space; `pulled` is its signed spatial action, and `gaugeFiscal` is the full metric bilinear form.

## 7. One analytic matrix root, one cover row, every period

This is the constructive core of [Work/F07.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F07.lean) and [Work/F07/MatrixRoot.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/F07/MatrixRoot.lean). Here \(Q\) is a whole row on a fixed finite type \(\iota\), with
\[
Q.\mathrm{strip}\ \eta\ A,\qquad
\mathrm{Funds}\ Q\ v\ A,\qquad
0<v\le A,\quad\eta>0.
\]

The source whole-matrix functions are
\[
\begin{aligned}
\mathrm{binInput}\ A\ X&=A^{-1}\,\boldsymbol{\cdot}\,X-1,\\
\mathrm{binSum}\ X
 &=\sum_{n=0}^{\infty}
      \mathrm{Ring.choose}\left(\frac12,n\right)
        \,\boldsymbol{\cdot}\,X^n,\\
\mathrm{binRoot}\ A\ X
 &=\sqrt A\,\boldsymbol{\cdot}\,
      \mathrm{binSum}(\mathrm{binInput}\ A\ X).
\end{aligned}
\]
`Ring.choose` is the generalized binomial coefficient, and `binSum` is its matrix power series. `binInput_bound` proves on the complete real spectral band
\[
\|\mathrm{binInput}\ A\ X\|\le1-A^{-1}v<1.
\]
The norm here is the full matrix \(L^2\) operator norm.

`rootCollar` uses its own source local constants
\[
\begin{aligned}
\sigma&=\eta/2,&
L&=\mathrm{matrixChart.toContinuousLinearMap},\\
C&=\|L\|+1,&
D&=(\eta-\sigma)^{-1}A,\\
\tau&=\min\left(\sigma,\frac{v/2}{CD}\right)>0,&
r&=1-A^{-1}(v/2)<1.
\end{aligned}
\]
`matrixChart` converts the fixed native matrix coordinate norm to its operator norm; its dimension \(\iota\) is fixed before any period.

The derivative supplier `readDeriv` is itself a weighted-series calculation. For a scalar Laurent coefficient sequence `f` with `Width η A f`, and \(0<\sigma<\eta\),
\[
(\mathrm{size}\,i)\exp(\sigma\,\mathrm{size}\,i)
\le(\eta-\sigma)^{-1}\exp(\eta\,\mathrm{size}\,i).
\]
Indeed, \(1+(\eta-\sigma)\mathrm{size}\,i
\le\exp((\eta-\sigma)\mathrm{size}\,i)\), and division by \(\eta-\sigma>0\) proves the displayed bound. Thus the differentiated series is absolutely dominated by the original paid coefficients:
\[
\begin{aligned}
\|\mathrm{fderiv}\,\mathbb C\,(\mathrm{read}\,f)\,p\|
&\le\sum_i
 (\mathrm{size}\,i)\exp(\sigma\,\mathrm{size}\,i)|f\,i|\\
&\le(\eta-\sigma)^{-1}
 \sum_i\exp(\eta\,\mathrm{size}\,i)|f\,i|\\
&\le(\eta-\sigma)^{-1}A.
\end{aligned}
\]
Termwise differentiation is justified by this summable majorant. Integration along the segment in the convex strip gives the exact `readDiff` inequality
\[
|\mathrm{read}\,f\,p-\mathrm{read}\,f\,q|
\le(\eta-\sigma)^{-1}A\,\|p-q\|.
\]

For \(p\in\mathrm{strip}\,\tau\), the source local \(q\) is its real part. This scalar row estimate and the fixed matrix norm conversion give
\[
\|p-q\|\le\tau,\qquad
\|Q.\mathrm{read}\,p-Q.\mathrm{read}\,q\|
\le CD\tau\le v/2.
\]
Consequently
\[
\begin{aligned}
\|\mathrm{binInput}\ A\,(Q.\mathrm{read}\,p)\|
&\le\|\mathrm{binInput}\ A\,(Q.\mathrm{read}\,q)\|
 +A^{-1}\|Q.\mathrm{read}\,p-Q.\mathrm{read}\,q\|\\
&\le1-A^{-1}v+A^{-1}v/2
 =1-A^{-1}(v/2)=r<1.
\end{aligned}
\]
This common strict inequality supplies one analytic branch for every eligible \(Q\).

`binRoot_on_band` proves, at every real momentum,
\[
\begin{aligned}
(\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p))^\dagger
 &=\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p),\\
\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p)\,
\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p)
 &=Q.\mathrm{read}\,p,\\
\sqrt v\,\mathrm{sqLength}\,x
 &\le\mathrm{pairingRe}(\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p))\,x\,x
 \le\sqrt A\,\mathrm{sqLength}\,x.
\end{aligned}
\]
The proof evaluates the entire matrix power series by the spectral theorem and the scalar binomial identity for the positive square root.

`makeRoot` obtains \(k\) with \(\|\mathrm{binSum}\,X\|\le k\) whenever \(\|X\|\le r\), and chooses
\[
K=\sqrt A\,k,\quad e=\tau/3,\quad
M0=K\left(2\frac{1+e}{e}\right)^4,\quad
B=\max(M0,\sqrt A).
\]
The power \(4\) is `Fintype.card Axis`. The source row `P` has coefficients
\[
P\,i\,j\,x
=\mathrm{Re}\left(
 \mathrm{market}
  \bigl(\lambda p,\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p)\,i\,j\bigr)
  \ 0\ x\right).
\]
This defines the entire matrix row; its native storage indices do not restrict its arguments.

`Vane.issues` supplies the coefficient cost \(M0\). `Vane.paints`, `Row.conjugate`, and `binRoot_conj` give
\[
\forall p,\ \mathrm{star}\,p=p
\Longrightarrow
P.\mathrm{read}\,p=\mathrm{binRoot}\ A\,(Q.\mathrm{read}\,p),
\]
hence
\[
\mathrm{Funds}\ P\ \sqrt v\ B,\qquad P.\mathrm{strip}\ e\ B.
\]

`squarePeriods` transfers the exact whole-symbol identities by the finite Fourier matrix. For every \(n:\mathrm{Side}\),
\[
(P.\mathrm{acts}\,n)^{\mathsf T}=P.\mathrm{acts}\,n,\qquad
Q.\mathrm{acts}\,n=(P.\mathrm{acts}\,n)^{\mathsf T}P.\mathrm{acts}\,n.
\]
Its local `c = (n.val : ℂ)^4` is nonzero; cancellation of `rotations n ι` uses its Gram matrix \(c\,1\). The row \(P\) is chosen before \(n\).

`F07.answer` first replaces the input upper bound by \(\max(v,A)\); the present two-form application already has \(A>v\). `positive_root` applies `obey_band` to the root row and proves that \(P.\mathrm{acts}\,n\) is positive semidefinite for every \(n\).

## 8. Exact assembly of `strong_bed`

These names are the local witnesses in `strong_bed`. With family \(w(i)=i\) over all `Train j`, it obtains:

| Source supplier | Retained witnesses |
|---|---|
| `heart_banked k hk hj w` | common width \(\eta>0\), price \(G>0\) for `pink` and `blue` |
| `(heart_heats k hk hj w).1.funds` | band \([a,X]\), \(a,X>0\), for every `pink` |
| `(insurance k l hk hl hj w).1.funds` | band \([b,Y]\), \(b,Y>0\), for every `amend` |
| `insurance`, amended row stock | width \(\rho>0\), price \(U>0\) |
| `pledge_warm`, pledge row stock | width \(\mu>0\), price \(V>0\) |

It sets
\[
\gamma=b/2>0,\qquad C=U+\gamma+Y,
\]
and defines, for every permitted clip \(p\) and history \(R\),
\[
\mathrm{paid}\ p\ R
=\mathrm{minusRows}(\mathrm{amend}\ k\ l\ R)
 \bigl(\mathrm{scaleRows}\ p.\mathrm{direct}\
      (\mathrm{unitRow}(\mathrm{TypeFace}\,2))\bigr).
\]
The clip definition gives \(p.\mathrm{direct}>0\). For every real momentum \(q\), every full complex two-form \(x\), and \(p.\mathrm{direct}\le b/2\),
\[
\begin{aligned}
\mathrm{pairingRe}((\mathrm{paid}\ p\ R).\mathrm{read}\,q)\ x\ x
&=\mathrm{pairingRe}((\mathrm{amend}\ k\ l\ R).\mathrm{read}\,q)\ x\ x
 -p.\mathrm{direct}\,\mathrm{sqLength}\,x\\
&\ge(b-p.\mathrm{direct})\,\mathrm{sqLength}\,x
 \ge\gamma\,\mathrm{sqLength}\,x,\\
\mathrm{pairingRe}((\mathrm{paid}\ p\ R).\mathrm{read}\,q)\ x\ x
&\le Y\,\mathrm{sqLength}\,x
 \le C\,\mathrm{sqLength}\,x.
\end{aligned}
\]
The row budget is \(U+p.\mathrm{direct}\le U+\gamma\le C\). This is the `low_ceiling` call.

`Work.F07.answer (TypeFace 2) C γ ρ` supplies \(s>0\), \(\nu>0\), and \(Q\), before \(p,R\), then a full row \(F\) for each `paid p R`:
\[
\mathrm{Funds}\ F\ s\ Q,\quad F.\mathrm{strip}\ \nu\ Q,\quad
\forall n,\quad
(\mathrm{paid}\ p\ R).\mathrm{acts}\,n
=(F.\mathrm{acts}\,n)^{\mathsf T}F.\mathrm{acts}\,n.
\]
The final choices are exactly
\[
\begin{aligned}
M&=\langle\mathrm{pink}\ k\ R,\ \mathrm{blue}\ k\ R,\
 \mathrm{amend}\ k\ l\ R,\ \mathrm{pledge}\ k\ l\ R,\ F\rangle,\\
\sigma&=\min\bigl(\eta,\min(\rho,\min(\mu,\nu))\bigr)>0,\\
B&=X+Y+V+U+G+\max(Q,0)>0,\\
\text{lower band}&=\min(a,b)>0.
\end{aligned}
\]

Every row budget is weakened to width \(\sigma\) and price \(B\), with all five rows retained. The full stack `M.full p n` has direct channel \(\sqrt{p.\mathrm{direct}}\,1\) and root channel \(F.\mathrm{acts}\,n\). `full_cover` gives
\[
\begin{aligned}
(M.\mathrm{full}\ p\ n)^{\mathsf T}(M.\mathrm{full}\ p\ n)
&=p.\mathrm{direct}\,1+
 (F.\mathrm{acts}\,n)^{\mathsf T}F.\mathrm{acts}\,n\\
&=p.\mathrm{direct}\,1+
 (\mathrm{amend}\ k\ l\ R).\mathrm{acts}\,n-p.\mathrm{direct}\,1\\
&=(\mathrm{amend}\ k\ l\ R).\mathrm{acts}\,n.
\end{aligned}
\]

`heart_inverse`, `obligations`, `forced_amend`, and the two `obey_band` calls supply the other six `Floor` fields. Their bands are weakened exactly to \([\min(a,b),B]\). `positive_root` retains `regularRoot M`. At `Train.top j`, `top_metric` gives `pulse = vault = 1` on the real cube; `Whole.eq_on` then gives
\[
\forall n:\mathrm{Side},\qquad M.\mathrm{diagonal.acts}\,n=1.
\]

## 9. The scheduled history preserves the all-period statement

`strong_pledges` first uses `buys` to obtain positive thresholds \(\delta\,j\,t\), then chooses
\[
l\,i=\max(\delta\,i\,i,\delta\,(i+1)\,i).
\]
The neighboring cases in `Mag j t` are \(t=j\) and \(t+1=j\). Thus the same \(l\) pays both neighboring transitions.

With source `HopQuote` witnesses \(S,E,T,n\) and `strong_bed` witnesses \(\gamma,t,e,u\), the `MapPrices X` table is
\[
\begin{aligned}
X.\alpha\,i&=\min(t\,i,\min(S\,i\,i,S\,i\,(i-1))),\\
X.\Omega\,i&=\max(u\,i,\max(T\,i\,i,T\,i\,(i-1))),\\
X.\eta\,i&=\min(e\,i,\min(E\,i\,i,E\,i\,(i-1))),\\
b\,i&=\max(n\,i\,i,n\,i\,(i-1)).
\end{aligned}
\]
The names \(\alpha,\Omega,\eta\) render the source fields `α`, `Ω`, `η`. These functions are chosen before any `Levels A` or horizon.

`strengthened_shelves` applies the strengthened bottom theorem at the entire history `location A N i`. The chosen row is `H i N`; the horizon defines
\[
M.H\,N\,i=H\,i\,N.
\]
Its `Rack.traces` field is exactly
\[
\begin{aligned}
\forall N,i,\ i\le N\Longrightarrow
\forall n:\mathrm{Side},\
\mathrm{Floor}\ &(M.H\,N\,i)\ (A.\mathrm{params}\,i).\mathrm{clip}\ n\\
 &(X.\eta(A.\mathrm{clock.J}\,i))\
 (X.\Omega(A.\mathrm{clock.J}\,i)).
\end{aligned}
\]
`SmoothMetric` simultaneously retains the positive root for every such \(N,i\).

The actual next producer is `decide_kernel` in [UVExtension/Free/Lease.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Free/Lease.lean). Its source price table is
\[
\begin{aligned}
K.\alpha\,j&=\min(Q.\alpha\,j,\min(t\,j\,j,t\,(j-1)\,j)),\\
K.\Omega\,j&=\max(Q.\Omega\,j,\max(u\,j\,j,u\,(j-1)\,j)),\\
K.\eta\,j&=Q.\eta\,j.
\end{aligned}
\]
After choosing new towers it defines `T := { B with towers := t }`. Therefore
\[
T.H=B.H
\]
as an exact function equality, the first field of `Retained T B`. Its `Suffices.all` proof is
`floor_revise`, with the lower bound unchanged and the upper bound enlarged from `Q.Ω` to `K.Ω`.
The complete metric, inverse, diagonal pair, roots, and all-period quantifier are retained.

The final top replacement is `retarget_arc` in [UVExtension/Case/Valence.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Case/Valence.lean). With its `spin_cost` witnesses \(t,v\), it sets
\[
\begin{aligned}
K'.\alpha\,i&=\min(K.\alpha\,i,t\,i),\\
K'.\Omega\,i&=\max(1,\max(K.\Omega\,i,v\,i)),\\
K'.\eta\,i&=\min(1,K.\eta\,i).
\end{aligned}
\]
For \(i<N\), the entire `Bed` is unchanged and `floor_mono` weakens only the bounds. For \(i=N\), the replacement is `Design.bed p`:
\[
\begin{aligned}
\mathrm{Design.bed}\,p
&=\langle\mathrm{spike}\,1,\mathrm{spike}\,1,
 \mathrm{spike}\,1,\mathrm{spike}\,1,
 \mathrm{spike}(\sqrt{1-p.\mathrm{direct}})\rangle,\\
(\mathrm{spike}\,v).\mathrm{acts}\,n&=v\,1,\qquad
(\mathrm{spike}\,v).\mathrm{read}\,q=v\,1,\\
p.\mathrm{direct}\,1+
 \bigl(\sqrt{1-p.\mathrm{direct}}\bigr)^2\,1&=1
 \quad(0<p.\mathrm{direct}\le1).
\end{aligned}
\]
`spike v` is the source row supported at zero cover displacement, with whole symbol \(v\,1\).

`Design.level` proves all `Floor` fields at every \(n\), with lower bound at most \(1\) and upper bound at least \(1\). Hence `retarget_arc` exports
\[
\begin{aligned}
\forall N,i,\ i\le N\Longrightarrow
\forall n:\mathrm{Side},\
\mathrm{Floor}\ &(H.H\,N\,i)\ (a.\mathrm{params}\,i).\mathrm{clip}\ n\\
 &(K'.\eta(a.\mathrm{clock.J}\,i))\
 (K'.\Omega(a.\mathrm{clock.J}\,i)).
\end{aligned}
\]
`spin_cost` also repairs the adjacent tower. This note checks its exact metric-preservation and top-metric branches; the separate tower-cost proof is outside this metric derivation.

## 10. Why the consumer needs every period

The stationary consumer is `Stationary.range_field` in [Next/STATIONARY/Block/Static.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Block/Static.lean). Here `slug` is the full Euclidean norm:
\[
\begin{aligned}
&\sigma>0,\quad V.\mathrm{strip}\ \sigma\ A,\quad
\forall n:\mathrm{Side},\
(V.\mathrm{acts}\,n)^{\mathsf T}=V.\mathrm{acts}\,n
\land\mathrm{Numeric}(V.\mathrm{acts}\,n)\ \varepsilon\ C\\
&\Longrightarrow
\forall p,\ \mathrm{star}\,p=p,\ \forall x,\quad
\varepsilon\,(\mathrm{slug}\,x)^2
\le\mathrm{Re}\,
 \mathrm{dotProduct}(\mathrm{star}\,x)(V.\mathrm{read}\,p*_{\!v}x).
\end{aligned}
\]
`mesh_stride` supplies real mesh momenta converging to the chosen \(p\); `credit_plane` obtains the inequality at each mesh point from its corresponding period. The row bound makes the complete symbol continuous. Taking the limit preserves the same \(\varepsilon\). A hypothesis at one period would not supply this argument.

On the complete color-valued two-form space, `tessH G B p` is `B.metric.read p` tensored with the identity on the whole color space. `pageD G 1 p` is the full color-valued exterior derivative, and
\[
\mathrm{rug}\ G\ B\ p
=(\mathrm{pageD}\ G\ 1\ (-p))^{\mathsf T}
 \mathrm{tessH}\ G\ B\ p\
 \mathrm{pageD}\ G\ 1\ p.
\]
`Bed.holo` and `rug_test` yield
\[
\varepsilon\,(\mathrm{slug}\,x)^2
\le\mathrm{Re}\,
 \mathrm{dotProduct}(\mathrm{star}\,x)
 (\mathrm{tessH}\ G\ B\ p*_{\!v}x),
\]
\[
\varepsilon\,
 \bigl(\mathrm{slug}(\mathrm{pageD}\ G\ 1\ p*_{\!v}x)\bigr)^2
\le\mathrm{Re}\,
 \mathrm{dotProduct}(\mathrm{star}\,x)
 (\mathrm{rug}\ G\ B\ p*_{\!v}x).
\]
The second passage uses
\((\mathrm{pageD}\ G\ 1\ (-p))^{\mathsf T}
=(\mathrm{pageD}\ G\ 1\ p)^\dagger\)
at real \(p\), then evaluates the first inequality on the complete vector
\(\mathrm{pageD}\ G\ 1\ p*_{\!v}x\).
These are the physical bounds used in `one_loop_uniform_remainder_derivation.md`.

## 11. Exact scope of the completed reconstruction

| Step | Checked here | Remaining imported proof content |
|---|---|---|
| Entire finite history → regular `bulb/bend` | Actual definitions, complete noise list, \(2C\) bound, harmonic values, full cancellation, positive lower bound | Cumulative-filter and alias estimates named in section 3 |
| Regular symbols → cover rows | Overlap and reality identities, budget and reciprocal-collar constants, exact `record` identification | Laurent contour estimates and transitive analytic gluing |
| Positive row → full inverse row | Determinant bound, adjugate construction, common collar, inverse band, equality at every period | General spectral and holomorphic library results |
| Full inverse correction | Both positivity calculations, exact matrix identities, harmonic normalization, potential-form symmetry interface | Upstream signed filter identities used by `apply_bill` |
| Positive row → positive root row | Complete collar calculation, matrix branch, coefficient price, real-row identity, all-period Gram identity | Transitive binomial-series and Laurent library proofs |
| Physical history installation | `strong_bed` constants and every `Floor` field, `strong_pledges` order, exact `Retained` equality, all-period top replacement | `Flight.frontier` and full C3/tower-cost machinery |
| Stationary consumer | All-period-to-all-real-momentum passage and full color-valued inequalities | No new claim about the nonlinear fluctuation producer |

The registry distinguishes a read definition/contract, a directly read source proof body, and an imported analytic frontier. Its checker compares whole-file bytes with the recorded hashes and original archive, and checks exact declaration tokens and referenced registry IDs. It does not elaborate Lean or verify the semantic dependency graph.

