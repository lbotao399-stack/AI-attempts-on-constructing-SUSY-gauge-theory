# Bare Wilson free energy and the scale of the plaquette

For any source gauge group let $d=G.\mathrm{lieDim}$. At side $n\ge2$, write $V=n^4$ and let $Z_n(\beta)$ be the original partition against product probability Haar. Its log partition per positive face is $\log Z_n(\beta)/(6V)$.

For $\beta\ge1$ set $r=\beta^{-1/2}$. Use the lower constant $a$ from the source's `integral_budget` and put $B=\max(1,b)$, where $b$ is the upper constant in `shell_volume`. Then $0<a\le1\le B$, and the one-link Haar mass $H$ of the chord ball of radius $r/4$ satisfies $ar^d\le H\le Br^d$. With $M=\mathrm{multiplier}(G,1/4)$ from the relative Haar estimate, the tree bounds give

$$
e^{-3V}(a\beta^{-d/2})^{3V+1}
\le Z_n(\beta)\le Z_n(\beta/2)
\le (eMB\beta^{-d/2})^{3V-3}.
$$

Dividing the logarithms by $6V$ and taking $C=2-\log a+\log B+\log M>0$ yields

$$
\left|\frac{\log Z_n(\beta)}{6V}+\frac d4\log\beta\right|
\le C+\frac{d\log\beta}{V}.
$$

In particular, along **every** joint limit $n,\beta\to\infty$,

$$
\left|\frac{\log Z_n(\beta)}{6V\log\beta}+\frac d4\right|
\le\frac C{\log\beta}+\frac dV
\longrightarrow 0.
$$

The link counts $3V+1$ and $3V-3$ have the same extensive term $3V$. Multiplying by the Haar exponent $d/2$ and dividing by $6V$ gives $d/4$. For the submitted $SU(2)$ group this gives $-3/4$ for $\log Z_n(\beta)/(6V\log\beta)$. [Haar estimates](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/RANK/Haar.lean#L140-L177) · [Partition bounds](OctoberPlaquettePressure.lean) · [Haar multiplier and finite plaquette bound](tuned_wilson_plaquette.md) · [Finite error](OctoberWilsonFreeEnergy.lean)

For simple $G$, one has $d>0$. Choose the fixed coupling multiplier

$$
T=\exp\!\left(\frac{4(2C+2)}d\right)>1.
$$

Monotonicity of the mean total energy and equality of the $6V$ individual means give, for every specified positive plaquette $P$,

$$
\begin{aligned}
(T-1)\beta\langle G.\mathrm{price}(U_P)\rangle_\beta
&\ge\frac{\log Z_n(\beta)-\log Z_n(T\beta)}{6V}\\
&\ge\frac d4\log T-2C-
\frac{d\bigl(\log\beta+\log(T\beta)\bigr)}{V}\\
&=2-\frac{d\bigl(2\log\beta+\log T\bigr)}{V}.
\end{aligned}
$$

On every successful tuned sequence the bare coupling tends to infinity and $(\log\beta)/V\to0$, even when the target and the physical period move. Thus eventually, uniformly in the chosen face,

$$
\frac1{T-1}\le
\beta\langle G.\mathrm{price}(U_P)\rangle_\beta
\le 3+\log M .
$$

[Joint limits and lower bound](OctoberWilsonScaleLimits.lean) · [Successful trials](OctoberTunedWilsonPressure.lean)
