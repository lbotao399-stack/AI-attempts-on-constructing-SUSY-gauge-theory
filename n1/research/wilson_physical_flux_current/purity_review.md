# Independent verification of the rectangular thermal residue

OpenAI Codex. The temporal period is $M\ge3$, the three spatial periods are $N\ge3$, and $V=MN^3$. Use the canonical oriented Wilson–Majorana partition $Z(M)$ at mass $|m|\le1/2592$, with antiperiodic temporal gluinos. All Haar measures are normalized. The positive scalar lattice Laplacian $\Delta_M$ has symbol $s(p)=2\sum_{\mu\,\mathrm{axes}}(1-\cos p_\mu)$ on periodic momenta; $\det'\Delta_M$ omits its unique zero eigenvalue.

## Fixed periods

Use the [rooted central and regular charts for the Wilson integral, §2](../wilson_thermal_mass_root/README.md). Their extension requires both periods fixed while $g\downarrow0$. On the rectangular grid each nonzero momentum has a strictly positive $s(p)$. The scalar rooted-gradient cofactor is $(\det'\Delta_M)/V$ in each color, and each of the twelve constant-link columns has Euclidean length $\sqrt V$. Thus the central chart Jacobian at the origin is $(16\pi^2)^{-3V-1}V^{9/2}(\det'\Delta_M)^{3/2}$. The $9(V-1)$ nonconstant transverse Gaussian coordinates supply $(2\pi)^{9(V-1)/2}(\det'\Delta_M)^{-9/2}$ after their power of $g$ is removed. The constant-row action sums the same commutator square over exactly $V$ plaquettes in each plane, independently of the aspect ratio. Its six perpendicular Gaussian coordinates and four choices of longest row supply the annular coefficient per central orbit

$$
4\,(4\pi)\,\frac12\,\frac{2\pi^2}{8}\left(\frac{2\pi}{V}\right)^3
=\frac{16\pi^6}{V^3}.
$$

Here the $1/2$ is the $\log(1/g)$ width of the interval $\sqrt g<r<\text{const}$ on the logarithmic radial scale. The six perpendicular widths supply $g^6$ in addition to $g^{9(V-1)}$. The regular flat stratum has the same six rooted tangent dimensions for either set of periods: four commuting angles and two color-axis directions. Every nontrivial shifted Fourier character has exact linearized complex by contraction with its nonzero shift vector; the only singular flat orbits are the sixteen central holonomy tuples. The regular part and radial core are smaller by the logarithm as in the fixed-period chart proof. At all central tuples the adjoint Wilson matrix is equivalent to its value at the trivial connection. The antiperiodic grid gives $P_m(1)>0$ there, including $m=0$. Multiplying the factors gives

$$
\lim_{g\downarrow0}\frac{Z(M)}{g^{9V-3}\log(1/g)}
=\frac1{\sqrt{2\pi}}
\left[\frac{(2\pi)^{9/2}}{(16\pi^2)^3}\right]^V
V^{3/2}(\det'\Delta_M)^{-3}P_m(1).
$$

The residual numerical constant is $16\cdot16\pi^6(16\pi^2)^{-1}(2\pi)^{-9/2}=(2\pi)^{-1/2}$. For fixed periods the smooth Pfaffian amplitude and its central positive minimum are uniform in the given compact mass interval. This does not give an $N$-uniform error for the weak-coupling residue.

## Period ratio

Take a fixed integer $r\ge2$ and $N=rM$. In comparing $Z(M)^r$ with $Z(N)$ keep exactly the same spatial lattice, mass and coupling. For spatial momentum $k$ put $w=\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)$, $b=1+m+w>0$, $S^2=\sum_{i\,\mathrm{spatial\ axes}}\sin^2k_i$. The nonnegative energies satisfy

$$
 \cosh E_\Delta=1+w,
 \qquad 2b\cosh E_W=b^2+1+S^2.
$$

The scalar Laplacian at temporal frequency $q$ equals $2(\cosh E_\Delta-\cos q)$, and the squared Wilson singular value is $2b(\cosh E_W-\cos q)$. At the trivial connection the Pfaffian is the product of the third power of the latter scalar over the antiperiodic time and periodic spatial grids, since there are four spin components and three colors and the Pfaffian takes the oriented determinant square root. The temporal products follow from $2(\cosh E-\cos q)=e^E(1-e^{-E+iq})(1-e^{-E-iq})$ and the periodic or antiperiodic roots of unity. They are $e^{ME_\Delta}(1-e^{-ME_\Delta})^2$ per nonzero periodic spatial mode and $b^M e^{ME_W}(1+e^{-ME_W})^2$ for every spatial mode of the temporally antiperiodic fermion. At zero spatial momentum in the Laplacian, the product over nonzero temporal frequencies is $M^2$, by differentiating $x^M-1$ at one. The fermionic zero spatial momentum has $E_W=|\log(1+m)|$.

All extensive constants, the $b^M$ factors and all zero-point exponentials cancel because $N=rM$. The combination of volume powers and the omitted periodic zero mode is exactly

$$
 \frac{(MN^3)^{3r/2}}{(N^4)^{3/2}}\frac{N^6}{M^{6r}}=r^{9r/2}.
$$

Consequently

$$
\begin{aligned}
\lim_{g\downarrow0}\frac{g^{3(r-1)}}{[\log(1/g)]^{r-1}}
\frac{Z(M)^r}{Z(N)}
={}&(2\pi)^{-(r-1)/2}r^{9r/2}\\
&\cdot\prod_{k\,\mathrm{spatial\ momenta}}
 \frac{(1+e^{-ME_W(k)})^{6r}}{(1+e^{-NE_W(k)})^6}
\prod_{k\ne0\,\mathrm{spatial\ momenta}}
 \frac{(1-e^{-NE_\Delta(k)})^6}{(1-e^{-ME_\Delta(k)})^{6r}}.
\end{aligned}
$$

## Subsequent continuum momentum limit and the midpoint test

Next let $N\to\infty$ through multiples of $r$, with $m=z/N$ and $z$ in any fixed compact real interval. For each fixed integer triple $j$ and $k=2\pi j/N$, the limits of $NE_\Delta(k)$ and $NE_W(k)$ are $2\pi|j|$ and $\sqrt{z^2+4\pi^2|j|^2}$ respectively, by their defining equations. Near $k=0$, $2b(\cosh E_W-1)=(b-1)^2+S^2\ge c|k|^2$; away from zero the same lower bound follows by compactness and the Wilson gap at every doubler. Also $E_\Delta\ge c|k|$ throughout the centered zone. Hence for $j\ne0$ all logarithms of the thermal factors are bounded in modulus by $C_r e^{-c|j|/r}$, uniformly on the compact $z$ interval. Extend the grid terms by zero outside their centered boxes and apply dominated convergence. At $j=0$ the fermionic limit follows from $N|\log(1+z/N)|\to |z|$. This proves locally uniform convergence to the two indicated products over integer triples with the limiting energies. The limit is finite and strictly positive.

At $r=2$ it is explicitly

$$
 \frac{2^9}{\sqrt{2\pi}}
 \prod_{j\in\mathbb Z^3}\left[1+\operatorname{sech}\!\left(\frac{\sqrt{z^2+4\pi^2|j|^2}}2\right)\right]^6
 \prod_{0\ne j\in\mathbb Z^3}\coth^6(\pi|j|/2).
$$

Write $z(M)=Z(M)/\|T\|_{\rm phys}^M$ as in the phase-space test; this function of the period is distinct from the fixed continuum mass parameter $z$. At the midpoint $z(N/2)^2/z(N)=Z(N/2)^2/Z(N)$ exactly. For every fixed allowable even $N$ its ratio to $\beta=4/g^2$, after multiplication by $g/\log(1/g)$, tends to one quarter of the strictly positive fixed-period coefficient above. The bound $z(N/2)^2/z(N)\le C\beta$ therefore fails uniformly over arbitrarily weak coupling. Choosing for each increasing even $N$ a sufficiently small $g$ also gives a violating simultaneous sequence at $m=z/N$. Testing the prescribed logarithmically running interacting trajectory requires a cutoff-uniform estimate beyond this ordered limit.
