# Fixed regulator and running collar: a finite normalized comparison identity

The original theorem fixes a smooth plaquette cutoff. A running narrow collar is a useful alternative lattice family. To identify the two continuum limits, compare the normalized marked readings on the same tuned trajectory. The following exact finite identity isolates the needed connected estimate without dividing by a cutoff which vanishes.

Let `P` be the finite plaquette set, `G` the remaining gauge/fermion weight (after taking the finite Berezin coefficient), and `F` any fixed marked source reading. Incorporate the common action factors into the plaquette weights `w_p^0,w_p^1` and set `w_p^u=(1-u)w_p^0+u w_p^1`. Keep the other bare parameters, field read and counterterms fixed for this interpolation. If these also vary, their derivatives give additional insertions, which are not included here. Write

```math
N_u(F)=\int F G\prod_{p\in P}w_p^u,\qquad D_u=N_u(1),\qquad
\omega_u(F)=N_u(F)/D_u .
```

Assume all finitely many product terms are integrable and that `D_u\ne0` throughout `[0,1]`. Define the unnormalized marked insertion

```math
J_{p,u}(F)=\int F G(w_p^1-w_p^0)\prod_{q\ne p}w_q^u.
```

**Proposition (exact connected source transfer).** The following identity holds for arbitrary real or complex finite Berezin readings, and in particular for the normalized reflected word forms:

```math
\omega_1(F)-\omega_0(F)
=\int_0^1\sum_p\frac{J_{p,u}(F)-\omega_u(F)J_{p,u}(1)}{D_u}\,du .
```

**Proof.** Each numerator is a finite polynomial in `u`. Differentiate the product by choosing one plaquette. Then differentiate the quotient, using the same vacuum denominator for all marked readings, and integrate. No positivity or inverse cutoff is used. □

For a sequence of cutoffs, a sufficient limit criterion is

```math
\int_0^1\sum_p
\left|\frac{J_{p,u}(F)-\omega_u(F)J_{p,u}(1)}{D_u}\right|du=o(1)
```

for each fixed smeared source word, including the reflected products and the prescribed local coincidence terms. The same assertion for the Ward insertions transfers those identities. A multiscale estimate of this connected quantity can retain the cancellation of the vacuum contributions. A per-plaquette unconnected error alone gives a bound with a volume factor: for a fixed four-volume, if `a^{-4}=\exp(\Theta(\beta))`, then `a^{-4}\exp(-s^2)` does not tend to zero when `s^2=o(\beta)`. Gaussian-scale convergence of the regulator on compact rescaled sets is therefore not a substitute for this estimate.

## Smooth collar and the finite Ward insertion

Use the smooth SU(2) class function `v(U)=1-\tfrac12\operatorname{Re}\operatorname{tr}U`, which is comparable to the square of the distance to the identity near the identity. Let `t>0`, `0<\eta\le1`, and choose a smooth `\chi:\mathbb R\to[0,1]` with `\chi(x)=1` for `x\le0` and `\chi(x)=0` for `x\ge1`. A smooth running collar is

```math
r(U)=e^{\beta q(U)}\chi\left(\frac{v(U)-t^2}{\eta t^2}\right).
```

For a fixed unit link generator and an incident plaquette, the exact product derivative is

```math
D_e[e^{-\beta V}r]=
e^{-\beta V+\beta q}\left[
\beta(D_eq-D_eV)\chi+
\frac{D_ev}{\eta t^2}\chi'\right].
```

On the transition shell `t^2\le v\le(1+\eta)t^2` one has `|D_ev|\le C t`: the derivative of the trace at the identity vanishes, and the first derivative is smooth. Consequently the last term carries a cost `C/(\eta t)` before its weighted marked shell integral. If `q` vanishes to sixth order, then `|D_eq|\le Ct^5` there. These bounds describe the actual insertions, not the expectation estimate needed to discard them. A sharp collar is instead treated as a smooth regularization limit; its boundary derivative is a surface insertion. Existence of the trace limit and irrelevance in the interacting normalized Ward identity are additional assertions.

The fixed-regulator theorem and running-regulator theorem can thus be stated separately until the connected comparison and differentiated source estimates have been proved on the actual common hierarchy. No change to the frozen target, no transfer, and no score credit are asserted by this note.

On a truly retuned comparison trajectory the interpolation also differentiates the chosen scalar extraction, the coupling, the wave normalization and any mass counterterms. One may combine these terms into the single distinguished collar insertion with its actual relevant readings subtracted; the inherited zero-read array then follows the same complete live-root recursion. This is the multiscale form of the criterion, and requires the actual retuning derivative and marked transport bounds. Smallness of a bare hard mark in isolation does not control accumulated relevant readings.
