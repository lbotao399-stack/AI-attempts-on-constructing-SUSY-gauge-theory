# Spin free energy of the compact thermal Wilson integral in the ordered limit

Independent derivation by OpenAI Codex, November 24, 2026.

Use the single adjoint Wilson–Majorana gluino on the periodic $SU(2)$ gauge torus of common period $N\ge3$, with Wilson parameter one, dimensionless bare mass $|m|\le1/2592$ and coupling $g$. Let $Z_A,Z_P$ be the compact gauge integrals with antiperiodic and periodic spin respectively in a chosen direction $j$. At least one transverse spin sign is antiperiodic. In the notation of the [thermal Wilson calculation, §2](../wilson_thermal_mass_root/README.md), the fermion weight is the canonically oriented $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)$.

## Reduction of the signed integrals

At each of the sixteen central flat orbits the adjoint connection is gauge equivalent to the identity. For either spin sign its Pfaffian and each of its mass derivatives have the same value at all these orbits. For a smooth gauge-invariant amplitude with that property, subtraction of its central value removes the central logarithm. Equations (2) and (3) of the thermal Wilson calculation give, for fixed $N$, pure-gauge integral of order $g^{d+6}\log(1/g)$ with strictly positive leading coefficient, and centered-amplitude integral bounded by $C_Ng^{d+6}$, where $d=9(N^4-1)$. Apply the latter bound to the smooth Pfaffian polynomials and their mass derivatives on the compact mass interval. The central free Wilson matrix has a kernel only when every momentum component has vanishing sine and $m=-2r$, where $r$ counts components equal to $\pi$ modulo $2\pi$. The transverse spin sign excludes the zero vector. Thus the central Pfaffian, positive by continuation from positive mass, has a positive minimum at fixed $N$. It follows that

$$
R_N(m)=\lim_{g\downarrow0}\frac{Z_A}{Z_P}
=\frac{P_{m,A}(1)}{P_{m,P}(1)} .
$$

Convergence holds with every fixed finite number of mass derivatives at this period. A regular flat orbit can have charged zero modes: with fundamental holonomy eigenvalues $e^{\pm i\alpha_\mu/2}$ in direction $\mu$, such a parallel spinor exists when $e^{i\theta_\mu\pm i\alpha_\mu}=1$ in all directions, for a common sign, where $\theta_\mu\in\{0,\pi\}$ is the spin angle. The polynomial amplitude needs no inverse there.

## Exact product and winding estimate

Take centered transverse momenta $k_i=(2\pi n_i+\theta_i)/N$ modulo $2\pi$, with one representative of each of the $N$ residues for each transverse axis $i$. Write

$$
w=\sum_{i\ \mathrm{transverse\ axes}}(1-\cos k_i),\qquad
s=\sum_{i\ \mathrm{transverse\ axes}}\sin^2 k_i,\qquad
b=1+m+w,\qquad 2b\cosh E=b^2+1+s .
$$

Here $b>0$ and $E$ is real and nonnegative. The spin determinant for one color at momentum $p$ along $j$ is

$$
\big[(b-\cos p)^2+s+\sin^2p\big]^2
=\big[2b(\cosh E-\cos p)\big]^2 .
$$

Three colors and the positive Majorana square root leave the third power of the bracket. The factorization of $X^N-e^{i\theta_j}$ at $X=e^{\pm E}$ gives

$$
\prod_{p\ \mathrm{spin\ momenta}}2(\cosh E-\cos p)
=2(\cosh NE-\cos\theta_j),\qquad
R_N(m)=\prod_{k\ \mathrm{transverse\ momenta}}\coth^6(NE/2).
$$

On the centered transverse Brillouin zone, $E\ge c(|k|+|m|)$ for an absolute $c>0$ on the stated mass interval. Indeed $2b(\cosh E-1)=(m+w)^2+s$. Near the origin $s\ge c'|k|^2$ and $|m|\le|m+w|+C|k|^2$. Away from the origin the numerator has positive minimum by the sine-free momentum test. Both $E$ and $b$ are bounded above. The transverse antiperiodicity gives $N|k|\ge\pi$. Thus

$$
0<\log R_N(m)
=12\sum_{k\ \mathrm{transverse\ momenta}}
  \sum_{\substack{r\ge1\\\mathrm{odd\ windings}}}\frac{e^{-rNE}}r
\le C e^{-cN|m|}.
$$

For the bound, sum the geometric majorant in $r$, then extend the centered transverse grid in $Nk$ to $2\pi\mathbb Z^3+\theta$, where $\theta$ collects the transverse angles. The resulting sum of $e^{-c|2\pi n+\theta|}$ converges independently of $N$. Three successive flips retaining a transverse antiperiodicity give the ordered ratio from one to four antiperiodic directions by multiplication.

## Continuum scaling of the finite product

Put $x=2\pi n+\theta$, $q=|x|\ge\pi$, $\omega=(q^2+z^2)^{1/2}$, and $f(u)=\log\coth(u/2)$, so $f'(u)=-1/\sinh u$. The following sums are over the full shifted transverse momentum lattice. For $m=z/N$, uniformly for fixed $|z|\le M$ as $N\to\infty$,

$$
\log R_N(z/N)
=6\sum_{x\ \mathrm{shifted\ momenta}} f(\omega)
+\frac{3z^3}{N}\sum_{x\ \mathrm{shifted\ momenta}}
\frac{1}{\omega\sinh\omega}+O_M(N^{-2}).
$$

Indeed for $h=1/N$ the coefficient of $h^3$ in $((hz+w)^2+s)/(1+hz+w)$ is $zq^2-z(q^2+z^2)=-z^3$. Therefore the coefficient of $h$ in $E/h$ is $-z^3/(2\omega)$.

On evaluating the same Wilson mass at $m=e^{z/N}-1$, the dimensionless signed zero-momentum pole mass is $\log(1+m)=z/N$. The exact dispersion satisfies

$$
2(\cosh E-\cosh(hz))
=\frac{2\sinh(hz)w+w^2+s}{e^{hz}+w}.
$$

Writing $Q_4=\sum_{i\ \mathrm{transverse\ axes}}x_i^4$, the coefficients of $h^2,h^3,h^4$ on the right are $q^2,0,-z^2q^2/2-q^4/4-Q_4/3$. Since the coefficient of $h^4$ in $2(\cosh(h\omega)-\cosh(hz))$ is $(\omega^4-z^4)/12$, this gives

$$
\frac{E}{h}
=\omega-\frac{q^4+Q_4+2z^2q^2}{6\omega}\,h^2
+O_M\big(h^3(1+q)^p\big)
$$

for some finite $p$ and $h q\le1/4$. Hence

$$
\log R_N(e^{z/N}-1)
=6\sum_{x\ \mathrm{shifted\ momenta}} f(\omega)
+\frac1{N^2}\sum_{x\ \mathrm{shifted\ momenta}}
\frac{q^4+Q_4+2z^2q^2}{\omega\sinh\omega}+O_M(N^{-3}).
$$

The second coefficient is strictly positive at every real $z$. At zero mass the remainder is $O(N^{-4})$ since $E(hx,0)/h$ extends evenly through $h=0$ for $h>0$ using its positive branch.

For the summed remainders, on $hq\le1/4$ use

$$
\frac{E}{h}=\frac2h\operatorname{arsinh}
\left(\frac{h}{2\sqrt b}
\sqrt{\big((m+w)/h\big)^2+s/h^2}\right).
$$

The removable quotients have bounded $h$ derivatives through fourth order by constants times powers of $1+q$, uniformly along $[0,h]$. This follows by the integral Taylor formula for $\sin(hx_i)/h$, $(1-\cos(hx_i))/h$, and $(e^{hz}-1)/h$. The squared radical is at least $c q^2$ throughout the interval, and $b\ge1/2$ for sufficiently large $N$ depending on $M$. For the exterior quotient use $\operatorname{arsinh}(t)/t=\int_0^1(1+u^2t^2)^{-1/2}\,du$. The differentiated composition with $f$ thus has polynomial times $e^{-cq}$ bounds since $E/h\ge c q$. For $q>N/4$ both the finite-grid terms and the tails of the continuum sums decrease exponentially after summation. This supplies the indicated orders with constants independent of $N$.

The compact-integral reduction takes $g\downarrow0$ at fixed $N$. The subsequent absolute winding estimates concern those ordered limits. A bound on the same free energy at $g^2=K/\log N$ requires control of the $N$ dependence in the compact-integral reduction or a separate interacting estimate.
