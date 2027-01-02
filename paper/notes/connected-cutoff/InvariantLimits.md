# Translation-invariant tempered extensions

`Paper.Occupied.lattice_tempered_invariant` takes the power estimate of `lattice_tempered_direct` on the actual mixed lattice readings, together with positive spacings tending to zero and physical periods tending to infinity. It produces one subsequence for all compact separated tests and all field columns, and continuous complex-linear extensions invariant under simultaneous translations on **all** joint Schwartz tests. For the exponents m and b of the window estimate the result controls weight $m+b+9$ and derivative order $m+b+1$. The proof also works for a cutoff profile varying along the sequence.

## From lattice translations to separated tests

For a positive shift t along a coordinate direction, split off $\lfloor t/a\rfloor$ lattice steps. The physical period eventually places the entire shifted compact support away from the seam. `Reflection.latticeCorrelation_steps` then equates the full reading with the reading shifted by the remainder, which lies in $[0,a)$. The union of the supports along that translation segment is contained in a compact separated window. The uniform finite order estimate on this window follows from pointwise convergence of the selected readings. Continuity of translation in Schwartz space makes the norm of the residual error tend to zero in that estimate. Negative translations follow by applying the positive result to the translated test. These steps prove `separated_limit_axis`, including equal-time configurations with distinct points.

## Correcting the extension

Fix an axis of simultaneous translation v with a real coordinate functional φ of norm at most one, $\varphi(v)=1$ and $\|v\|\le 1$. For the lattice product this is the coordinate of one chosen insertion. Write σ for `Real.smoothTransition` and $h(u)=\sigma(u+1)-\sigma(u)$. Given an extension T, use the scalar integral
$$
 \int_{\mathbb R} T\left(x\mapsto h(\varphi(x)) f(x+t v)\right)\,dt .
$$
It is invariant along v by translation of the integration variable. It preserves every existing translation symmetry in the kernel of φ. On the support of h and its derivatives,
$$
 |t|\le1+\|x+tv\|,\qquad
 \|x\|\le2(1+\|x+tv\|),\qquad
 (1+t^2)\|x\|^j\le 2^{w+1}(1+\|x+tv\|)^{w+2}
 \quad (0\le j\le w).
$$
Thus Leibniz's inequality gives an integrable majorant, a constant times $\mathrm{jetSize}(w+2,m)(f)/(1+t^2)$, whenever T is bounded by a constant times $\mathrm{jetSize}(w,m)$. No derivative order is lost.

For compact separated f, invariance on those tests changes the integrand to $T(x\mapsto h(\varphi(x)-t)f(x))$. Take N strictly larger than $1+|\varphi(x)|$ on that support. The integral is over $[-N,N]$. For $0\le u\le 1$,
$$
 \sum_{j=0}^{2N-1} h(\varphi(x)-u-j+N)
 =\sigma(\varphi(x)-u+N+1)-\sigma(\varphi(x)-u-N+1)
 =1 .
$$
Splitting the interval into unit pieces commutes only a finite sum with T. This proves exact agreement on the separated tests. `invariant_extension` repeats the construction along four axes. The zero-insertion case has trivial translations.

## Scope

The power estimate on the physical trajectory remains an input. This proves translation invariance of a choice of extension. It gives neither convergence of lattice contact terms nor continuous spin rotation covariance or Ward identities.

Use the [finite replay](README.md) with the original imports to check these proofs.
