# The action under the interacting measure

Write $V=n^4$ for the number of sites. For either choice $Y$ of A or P, [deficit_eq](FaceDeficit.lean) gives the Wilson deficit, with P evaluated on the embedded period of the original lift,

$$
D_Y=6V-\operatorname{action}_Y
=\frac12\sum_{\substack{x,\ \mu<\nu\\\mathrm{oriented\ plaquettes}}}
\|1-U_{Y,x,\mu\nu}\|^2.
$$

The norm is the operator norm in the fundamental representation. The gauge density $G_Y$ includes the prescribed smooth collar. For any real $t$, [bare_shift](FaceShift.lean) gives

$$
e^{t D_Y}G_Y(\beta)=e^{6Vt}G_Y(\beta-t).
$$

## Both tails

Use the [common scale](TiltPrice.lean) $S=e^{6V\beta}(\sqrt{\beta+1})^{-9V-3}$ of the [Haar bounds](VOLUME.md). Denote normalized product Haar measure by $dU$. For $1\le\beta\le n^2$ and $1\le L\le 2^n$, the two shifts $t=\beta/2$ and $t=-(L^2-1)(\beta+1)$ give [high_tail and low_tail](ActionTail.lean),

$$
\begin{aligned}
\int_{\beta D_Y\ge 2LV}G_Y(\beta)\,dU
&\le S(e^{-L}\,\mathrm{upperCost})^V,\\
\int_{\beta D_Y\le V/(2L^2)}G_Y(\beta)\,dU
&\le S(e\,\mathrm{gaugeCost}(4)L^{-9})^V.
\end{aligned}
$$

In the second integral $-t D_Y\le V$ and $\sqrt{\beta-t+1}=L\sqrt{\beta+1}$. This gives the power $L^{-9V-3}$ before dropping $L^{-3}$.

For every $q,B>0$, [common_shell](CommonShell.lean) supplies one $L\ge1$ such that $B^V$ times the sum of the two integrals is bounded by $q^V$ times each of the following quantities.

* Either original massless partition function on all sufficiently large allowed lattices.
* The undivided P total for each nonzero nonnegative separated pair, eventually in cutoff for all periods covering twice its test box in this coupling range. The threshold can depend on the pair.

[marked_tails](PairShell.lean) applies this bound to the actual saturated pair. [shell_signal](ShellSignal.lean) proves the two equivalences after deleting both tails from the magnetic denominator and the integrated minimum in the spread test. It retains the different period and cutoff quantifiers for the lower signal and the upper bounds. No lower signal of fixed physical size is inferred.

## The original energy and the complex coupling

For the [vacuum](WarmVacuum.lean) and [marked](WarmPair.lean) expectations, with the appropriate positive integral as divisor, the volume root of the first tilted bound gives a constant $C\ge1$ independent of cutoff,

$$
\left\langle e^{\beta D_Y/(2V)}\right\rangle\le C,\qquad
\left\langle\left(\frac{\beta D_Y}{2V}\right)^k\right\rangle\le k!\,C
\quad(k\in\mathbb N).
$$

For each vacuum [physical_range](ThermalMean.lean) also gives $cV\le\beta\langle D_Y\rangle\le 2CV$ for one $c>0$ and $1\le\beta\le n^2$ on sufficiently large allowed lattices. For the original massless functions $Z_{\rm A}, Z_{\rm P}$, [differentiating on the compact link space](IntegratedDerivative.lean) and using [the original ratio](PhysicalEnergy.lean) gives, with physical side $\ell$,

$$
\frac{d}{d\beta}\log\frac{Z_{\rm P}}{Z_{\rm A}}
=\langle D_{\rm A}\rangle-\langle D_{\rm P}\rangle,\qquad
\mathrm{energy}=\frac{3}{4\pi^2\ell^4}
(\langle D_{\rm P}\rangle-\langle D_{\rm A}\rangle).
$$

For $0\le\beta\le n^2$, [centered](ComplexWeight.lean) and [coupling_disk](CouplingDisk.lean) prove

$$
|z|\le\frac{\beta}{16CV}
\quad\Longrightarrow\quad
\left|e^{-6Vz}\frac{Z_Y(\beta+z)}{Z_Y(\beta)}-1\right|
=\left|\langle e^{-zD_Y}\rangle-1\right|\le\frac12.
$$

This controls zeros on a shrinking disk in the bare coupling. Cancellation between the two means at fixed physical volume, the required pressure estimates and the continuum Ward identity remain open.
