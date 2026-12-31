# What does the November mass fit determine?

[Six-flavor QCD, §108, pp. 875–876](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=875) · [Proof of the bounds](QcdFit.lean) · [Two-kernel check](check_qcd.py) · [Reflection and the pressure bound](qcd-reflection.md) · [Gluino mass](sources.md#axial-rotation)

In QCD the divergence of an axial current with two different flavor
labels measures a **sum** of masses. Six flavors give fifteen such
sums. For one gluino the same fit has no data. The discrete axial
rotation in Step 11 therefore needs its own proof.

## The loss and its minimizer

In (108.11) let $b_{ij}=b_{ji}$ be the real axial coefficient for
distinct flavors $i,j$ among the six. The two orientations enter (108.12)
with equal weight. Given complex readings $Z_{ij}$ in the two orders,
the [source estimator](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/MassiveCompletion/PCACReadout.lean#L16-L24)
takes $b_{ij}=(\operatorname{Re}Z_{ij}+\operatorname{Re}Z_{ji})/2$.
For trial masses $w_i$, use the source row sum $t_i$ and total $T$,

$$
 L(w)=\sum_{\substack{i\ne j\\\text{ordered flavors}}}
       (b_{ij}-w_i-w_j)^2,\qquad
 t_i=\sum_{\substack{j\ne i\\\text{flavors}}}b_{ij},
 \qquad T=\sum_{\substack{i<j\\\text{flavor pairs}}} b_{ij}.
$$

The derivative in $w_i$ receives the five pairs twice,

$$
 \frac14\frac{\partial L}{\partial w_i}
 =4w_i+\sum_{\substack{j\\\text{flavors}}} w_j-t_i .
$$

Summing the stationary equations gives
$10\sum_{\substack{j\\\text{flavors}}}w_j=2T$. Thus (108.13) and
the [Lean formula](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/MassiveCompletion/SixFit.lean#L17-L33)
coincide. For any displacement $p$,

$$
\begin{aligned}
 m_i^{\rm ren}&=\frac{t_i}{4}-\frac{T}{20},\\
 L(m^{\rm ren}+p)-L(m^{\rm ren})
 &=\sum_{\substack{i\ne j\\\text{ordered flavors}}}(p_i+p_j)^2\\
 &=8\sum_{\substack{i\\\text{flavors}}}p_i^2+
 2\left(\sum_{\substack{i\\\text{flavors}}}p_i\right)^2 .
\end{aligned}
$$

The mixed term vanishes by stationarity. The last line is positive
for every nonzero $p$.

## Sharp errors in (108.14)

Let $\mu_i$ be the reference masses and
$|b_{ij}-\mu_i-\mu_j|\le\delta_M$ for every distinct pair. This
also follows from the same bound in complex norm before averaging
the two readings. Exact sums give $m_i^{\rm ren}=\mu_i$.

For a pair containing $i$ the coefficient of its error in the
fitted mass is $1/4-1/20=1/5$. For all other pairs it is $-1/20$.
In the difference of two fitted masses the totals and the shared
pair both cancel. Consequently

$$
\begin{aligned}
 |m_i^{\rm ren}-\mu_i|
 &\le \left(\frac55+\frac{10}{20}\right)\delta_M
 =\frac32\delta_M,\\
 |(m_i^{\rm ren}-m_j^{\rm ren})-(\mu_i-\mu_j)|
 &\le \left(\frac44+\frac44\right)\delta_M
 =2\delta_M .
\end{aligned}
$$

Both constants are attained for symmetric real data. For the first,
put $+\delta_M$ on the incident pairs and $-\delta_M$ elsewhere.
For the second, put $+\delta_M$ on the four pairs containing only
$i$ of the two labels and $-\delta_M$ on the four containing only
$j$. Put zero on the rest. The bounds $2\delta_M,4\delta_M$ in
the manuscript follow as well.

## The size and sign of the changes of units

The [public statement](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Physics.lean#L59-L123)
requires a margin $h>0$. Assume $\mu_i\ge h$,
$|\mu_i-\mu_j|\ge h$, $\delta_M\le h/100$ and
$|v_{ij}-(\mu_i-\mu_j)|\le h/100$ for the vector coefficient $v_{ij}$.
The larger of the two reference masses is at least $2h$. Hence

$$
\begin{aligned}
 m_i^{\rm ren}&\ge197h/200,\\
 m_i^{\rm ren}+m_j^{\rm ren}&\ge3h-3h/100=297h/100,\\
 |m_i^{\rm ren}-m_j^{\rm ren}|&\ge h-2h/100=98h/100,\\
 \left|\frac{b_{ij}}{m_i^{\rm ren}+m_j^{\rm ren}}-1\right|
 &\le \frac{h/100+3h/100}{297h/100}=\frac4{297},\\
 \left|\frac{v_{ij}}{m_i^{\rm ren}-m_j^{\rm ren}}-1\right|
 &\le \frac{h/100+2h/100}{98h/100}=\frac3{98}.
\end{aligned}
$$

Both factors in (108.17) are positive. They are unchanged under pair
reversal when $v_{ji}=-v_{ij}$. Multiplying the two densities by these
factors turns (108.11) into (108.18) wherever (108.11) already holds.

The [application to the selected sequence](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Affina/Fit.lean#L16-L44)
uses a convergence and separation hypothesis and an error bound on
the current coefficients. The calculation above proves the numerical
implications. It supplies neither that sequence nor the field identities.
With just one flavor,
$\sum_{\substack{i\ne j\\\text{ordered flavors}}}(b_{ij}-w_i-w_j)^2=0$
for every trial mass. No mass or symmetry follows from minimizing it.

## What was replayed

The [QCD release](https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7)
has 222 reference and 7,597 submitted inputs. The 220 common inputs
were byte-identical. Lean parsed 217 modules reachable from the target
statement and 7,594 from the solution. Only two QCD modules are in the
import graph of the estimator. Both were compiled from their original
bytes in a fresh directory with only the pinned packages on the path.

| Module | Roots checked |
|---|---|
| **SixFit** | exact_fit, fit, unique, near |
| **PCACReadout** | pairRead_symm, fit_unique, estimate_error, positive_injective, relative_ratio, accumulate, fit_limit_of_relative_defects, fit_limit_of_accumulated_defects |
| [QcdFit](QcdFit.lean) | stability, ratios, loss, calibration, one_flavor |

Lean replayed all 17 roots from an empty environment, including 15,322
declarations from 588 modules. The export contained 65,236,858 bytes,
SHA-256 **479acb891ecab8b7a1a74893a9454c2fa729c81ae89f6b1e3dd00568d9ec5b03**.
The separate kernel accepted all 14,615 export records in verified mode.
Both checks allow only propositional extensionality, classical choice
and quotient soundness. Neither checks the full
[interacting six-flavor theorem](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Statement.lean#L39-L59).

Use the [same tool paths as for the adjoint calculation](verification.md#reproduce-the-checks).
The single-path invocation checks just the release and import graph.

```sh
git clone https://github.com/yang-mills-group/OpenAI-QCD-20261104 "$work/qcd"
git -C "$work/qcd" checkout --detach 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7
python3 -I -B paper/check_qcd.py "$work/qcd" "$work" "$exporter" "$checker"
```
