# Leading finite-mesh correction of the three-mode Wilson measurement

Let $M_{n,\mu}$ be the three measured modes on the matched bare Wilson torus and $\alpha(\mu)$ its infinite-volume transverse Taylor coefficient. For a simple gauge group, in every limit $\mu\downarrow0$ and $h/\mu\to0$ with $h=2\pi/n$,

$$
\lim\frac{M_{n,\mu}-\alpha(\mu)}{(h/\mu)^2}
=\frac{7C_A}{192\pi^2}
\left(\frac{16}{5}
+24\int_0^\infty s^2\left[\frac{d}{ds}
\frac1{s+(1+s)^{-9}}\right]^2ds\right)>0.
$$

In particular this holds for every physical-period sequence on the selected circuit, with $h/\mu=2\pi e^{-S.\mathrm{scale}(m)}/S.\mathrm{period}(k)$. The positive leading finite-volume effect here is the response of the specific three-external-mode stencil. [Funded schedule](OctoberFundedQuadratic.lean) · [Finite-mode identity](OctoberWilsonGrid.lean)

**Stencil expansion.** Denote by $F_\mu(t,k)$ the real weighted sum of the four *undifferentiated* ordered traces with weights $-1/4,1/2,1/4,-1/2$ for vector bubble, ghost bubble, vector tadpole and ghost tadpole. Thus $Q_\mu(k)=\partial_t^2F_\mu(0,k)$ and $\alpha(\mu)=\int Q_\mu(k)\,d^4k/(2\pi)^4$ on the centered periodic cube. Let $\langle\cdot\rangle_n$ denote the normalized grid sum. For $h\le\mu$ all real mixed derivatives of total order $j\le6$ entering the cells and the interval $|t|\le2h$ have magnitude at most $C_j(\mathrm{stone}(k)+\mu^2)^{-(2+j)/2}$ relative to the cell center. This follows by the compact scaled factor argument in the finite-part calculation, taking six derivatives there. For $j=6$ the weighted sum of the majorant is bounded by $C\mu^{-4}$ by the same inner-ball and dyadic counts. [Scaled factors and normalization](funded_wilson_finite_part.md)

The two sampled positive nodes agree with their negatives in the grid sum. Evenize it and use Taylor's formula through degree five. The fourth derivative has coefficient $(2^4-2)/4!=7/12$ after dividing the stencil by $h^2$. The sixth derivative bounds the remaining term by $C h^4/\mu^4$. In the internal variable, centered-cell integration gives

$$
\alpha(\mu)=\langle Q_\mu\rangle_n
+\frac{h^2}{24}\langle\Delta Q_\mu\rangle_n+E,\qquad
|E|\le C h^4/\mu^4 ,
$$

where $\Delta$ is the flat four-dimensional momentum Laplacian. The cell average of the square of each displacement coordinate is $h^2/12$. Periodicity gives $\int\Delta Q_\mu=0$. A second-order centered-cell estimate applied to $\Delta Q_\mu$ therefore gives $|\langle\Delta Q_\mu\rangle_n|\le C h^2/\mu^4$. Applying the same estimate to $\partial_t^4 F_\mu$ replaces its grid average by its integral with error bounded by $C h^2/\mu^4$. Hence

$$
\left|M_{n,\mu}-\alpha(\mu)-
\frac{7h^2}{12}\int_{(-\pi,\pi]^4}\partial_t^4F_\mu(0,k)
\frac{d^4k}{(2\pi)^4}\right|\le C(h/\mu)^4.
$$

**Continuum fourth derivative.** In this integral set $k=\mu u$ and rescale $t$ by $\mu$. The rescaled integrand for $\mu^2\int\partial_t^4F_\mu$ has magnitude bounded by $C(1+|u|)^{-6}$ on the rescaled cube. The bare analytic vertices and the scaled regulator denominators converge with four derivatives on compact $u$ sets. Dominated convergence therefore reduces the limit to the full continuum fourth derivative with unit regulator. Put $s=|u|^2$, $y=|u+t e_0|^2$, $f(s)=s+(1+s)^{-9}$ and $g(s)=\log f(s)$. Write $f[s,y]$ and $f[s,y,s]$ for its first and second divided differences. The opposite sign of $t$ gives the same fourth derivative. Up to terms independent of $t$, the orbital contribution before differentiation and angular integration has weighted factor

$$
2C_A u_1^2\left(\frac{2f[s,y,s]}{f(s)}
-\frac{f[s,y]^2}{f(s)f(y)}\right).
$$

The spin contribution is $-2C_A t^2/(f(s)f(y))$. These follow from the scalar-regulator and spin decomposition of the finite part. [Orbital and spin traces](funded_wilson_finite_part.md)

The change $u\mapsto-u-t e_0$ interchanges $s,y$ and preserves $u_1^2$. It permits symmetrizing the orbital parentheses before taking the integrated fourth derivative. To justify this on the infinite domain, insert a smooth radial cutoff equal to one for $|u|\le R$ and zero for $|u|\ge2R$. The change shifts this cutoff by $t e_0$. In the fourth derivative of the cutoff difference every nonzero term differentiates the cutoff at least once at $t=0$. With $m$ such derivatives its size is at most $C R^{-m}$ times $C R^{-2-(4-m)}$ from the orbital trace. Its support has volume at most $C R^4$, giving a total error bounded by $C R^{-2}$. The symmetrized parentheses simplify exactly to

$$
\frac{f[s,y,s]}{f(s)}+\frac{f[y,s,y]}{f(y)}
-\frac{f[s,y]^2}{f(s)f(y)}
=\frac{g'(y)-g'(s)}{y-s}.
$$

The $m$th derivative in $y$ at coincidence is $g^{(m+2)}(s)/(m+1)$. The sphere averages of $u_1^2$, $u_1^2u_0^2$ and $u_1^2u_0^4$ are $s/4,s^2/24,s^3/64$ respectively. The fourth derivative of any function $\phi(y)$ at $t=0$ is $12\phi''(s)+48u_0^2\phi'''(s)+16u_0^4\phi''''(s)$. Thus the averaged orbital trace divided by $C_A$ becomes

$$
2s g^{(4)}+s^2g^{(5)}+\frac{s^3}{10}g^{(6)} .
$$

For $j=2,3,4$ repeated integration by parts gives $\int_0^\infty s^j g^{(j+2)}(s)\,ds=(-1)^{j+1}j!\,g'(0)$. At infinity $g$ differs from $\log s$ by $\log(1+s^{-1}(1+s)^{-9})$, so all boundary terms there vanish. Including the radial factor $s\,ds$ yields orbital integral

$$
\left(-4+6-\frac{24}{10}\right)g'(0)
=-\frac25\frac{f'(0)}{f(0)}=\frac{16}{5}.
$$

For the spin term let $w=1/f$. Its radial fourth derivative with the same $s\,ds$ measure is

$$
-24\int_0^\infty\left(2sww'+s^2ww''\right)ds
=24\int_0^\infty s^2(w')^2\,ds .
$$

The boundary $s^2ww'$ is zero at both ends. Multiplication by $C_A/(16\pi^2)$ from the angular and radial normalization and by $7/12$ from the stencil proves the limit.
