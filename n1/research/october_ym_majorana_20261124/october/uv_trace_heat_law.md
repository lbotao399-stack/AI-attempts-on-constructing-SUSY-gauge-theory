# Ultraviolet energy law of the October stress trace

Take the defining $SU(2)$ Wilson family in its designated pure phase or its original unselected table. In each table let $\Theta$ be its stress trace with its own one-point value subtracted. Let $v_s$ be the positive-time word consisting of $\Theta$ at time $s/2$ at the spatial origin, for $s>0$. Write $C(s)$ for the trace correlation at times $-s/2,s/2$. A raw representative of $\Theta$ is used on the positive side. Time reflection and conjugation fix its **quotient** field, since $\mathrm{trace\_adj}$ applies to the centered scalar and $\mathrm{adj\_project}$ commutes with the projection. The finite bra uses the actual reflected representative. The original and selected tables use the same null classes. Hence the October Gram identity and translation invariance give

$$
\|v_s\|^2=C(s),\qquad
\langle v_s,E(t)v_s\rangle=C(s+t)\quad(t\ge0).
$$

The October trace coefficient in both tables is

$$
\lim_{s\downarrow0}s^8\log^2(1/s)\,C(s)=\frac9{\pi^4}.
$$

It gives $C(s)>0$ for sufficiently small $s$. For $t>s$ the same single insertion satisfies $v_t=E((t-s)/2)v_s$, and the heat operator is injective, so $C(t)>0$ for every $t>0$. [Trace adjoint](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Centered.lean#L63-L79) · [One-word Gram formula](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Estate.lean#L54-L80) · [Same-table connected coefficient](OctoberUnselectedTraceTransfer.lean)

Let $H$ denote the nonnegative generator of $E(t)$, and let $Y=sH$ be measured in the normalized state $v_s/\sqrt{C(s)}$. For every real $r\ge0$ its heat moment is

$$
\mathbb E_s e^{-rY}
 =\frac{C((1+r)s)}{C(s)}
 \longrightarrow (1+r)^{-8}.
$$

Indeed the ratio of the two weighted correlations tends to one and $\log(1/s)/\log(1/((1+r)s))\to1$. The power of $1+r$ is the remaining length factor. The same ratio with multiplier $1-u$ gives, for $0<u<1$,

$$
\mathbb E_s e^{uY}
 =\frac{\|v_{(1-u)s}\|^2}{\|v_s\|^2}
 =\frac{C((1-u)s)}{C(s)}
 \longrightarrow (1-u)^{-8}.
$$

The positive exponential moment follows by applying the spectral theorem to $v_s=E(us/2)v_{(1-u)s}$. This also proves that $v_s$ belongs to the domain of $e^{usH/2}$. [Kernel-checked length ratio](OctoberTraceHeatRatio.lean)

For nonnegative integer $r$, substitution $x=e^{-y}$ and seven integrations by parts give

$$
\int_0^1 x^r\frac{(-\log x)^7}{7!}\,dx
=\int_0^\infty e^{-(1+r)y}\frac{y^7}{7!}\,dy=(1+r)^{-8}.
$$

Polynomials are dense among continuous functions on $[0,1]$. The moments therefore determine the weak limit of the heat variable $x=e^{-Y}$. Its limiting law has no atom at zero, so applying $-\log x$ gives the energy law

$$
\Pr_s(Y\in dy)\ \Longrightarrow\ \frac{y^7e^{-y}}{7!}\,\mathbf 1_{y>0}\,dy .
$$

The bounded positive exponential moments give uniform integrability of every fixed power of $Y$. Its $q$th moment tends to $(q+7)!/7!$ for each integer $q\ge0$. In particular the scaled energy has limiting mean $8$ and variance $8$.

## Positive finite Wilson readings

Given any sequence $s\downarrow0$, prescribe increasing integers $m\ge2$, take $L=m^2$ in the [finite Wilson histogram](wilson_heat_histogram.md), and use heat step $\tau=s$. At each prescribed $s,m$ select the cutoffs so the sum of absolute finite errors against the retained bins is at most $1/m$ and the observed sum is positive. The parity loss is at most $m/(m^2+1)<1/m$. Thus the finite heat law differs from the continuum law of $x=e^{-Y}$ by at most $1/(2\sqrt m)+2/m$ in Wasserstein distance of order one.

Assign the measured bin at $k/m$ the energy $-\log\max\{k/m,m^{-1/4}\}$. This function is $m^{1/4}$-Lipschitz on the closed interval. For the true state, the expected loss from capping $Y$ at $(\log m)/4$ is bounded by the integral of $e^{-y/2}\mathbb E_s e^{Y/2}$ above this endpoint. Writing $\widehat Y$ for the resulting finite energy reading and $\mathcal L_s(Y)$ for the continuum law,

$$
W_1\bigl(\mathcal L(\widehat Y),\mathcal L_s(Y)\bigr)
\le m^{1/4}\left(\frac1{2\sqrt m}+\frac2m\right)
   +2m^{-1/8}\frac{C(s/2)}{C(s)} .
$$

The last ratio tends to $2^8$. Weak convergence of the continuum law and its uniform exponential moment imply convergence in this distance as well. Consequently one sequence of positive finite Wilson measurements converges in mean transportation distance to the unit-rate gamma distribution of shape eight. Original Wilson probabilities give the unselected table. The reflected positive preparation gives the designated table. At every fixed stage the positions and bin coefficients are chosen before the torus, so the argument provides an existence statement for the cutoffs and no numerical cutoff rate. [Finite site measurements](OctoberWilsonRawSites.lean) · [Phase selection](compact_phase_preparation.md)

For any fixed set of distinct nonnegative integer shifts, the normalized Gram entry for $E(is)v_s$ and $E(js)v_s$ tends to $(1+i+j)^{-8}$. The limiting quadratic form for coefficients $c_i$ equals

$$
\int_0^1\left|\sum_{i\;\mathrm{chosen\ shifts}}c_i x^i\right|^2
\frac{(-\log x)^7}{7!}\,dx .
$$

Every nonzero polynomial has positive squared integral. Hence every fixed such matrix has full rank for all sufficiently small $s$, and sufficiently accurate finite Wilson Gram entries preserve this rank. For $t>s>0$ the normalized spectral measures of the **unscaled** energy $h$ in $v_t$ and $v_s$ have Radon–Nikodym derivative $C(s)e^{-(t-s)h}/C(t)$. They have the same support. A finite upper bound $M$ on it would put $Y\le sM$, contradicting the limiting positive mass above one. Thus this single-trace energy support is unbounded at every positive separation. The interacting light-gluino theory requires its own renormalized trace and uniform estimates.

[Independent AI scope review](uv_trace_heat_review.md) · [Lean replay of the translated words and trace ratio](heat_word_replay.json)

Spatial translates of the same word recover the joint momentum density and the October coefficient on the entire forward cone, including for the unselected table. [Four-momentum calculation and positive finite measurements](trace_cone_from_wilson_grams.md)
