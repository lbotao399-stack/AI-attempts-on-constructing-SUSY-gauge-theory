# Inverse purity and the compact flat connections

Fix the three spatial periods at $N$ and let the antiperiodic time period be $M\ge3$. With the same Wilson–Majorana transfer $T$ at both periods write $Z(M)=\operatorname{Tr}_{\rm phys}T^M$. All masses below satisfy $|m|\le1/2592$. The result concerns the full thermal integral. The first limit holds for fixed periods.

## The central residue on a rectangle

For $V=MN^3$, the periodic scalar lattice Laplacian $\Delta_M$ has one zero eigenvalue. Write $\det'\Delta_M$ for the product of the other eigenvalues and $P_m(1)$ for the oriented thermal Pfaffian at the identity field on this rectangle. Then
$$
 \lim_{g\downarrow0}\frac{Z(M)}{g^{9V-3}\log(1/g)}
 =\frac{1}{\sqrt{2\pi}}
 \left[\frac{(2\pi)^{9/2}}{(16\pi^2)^3}\right]^V
 V^{3/2}\frac{P_m(1)}{(\det'\Delta_M)^3}.
 \tag{11}
$$
Here the transfer uses the Haar and Berezin normalization of the spacetime integral. Any common per-step scalar cancels from the ratios below.

To extend the [central residue proof, §2](../wilson_thermal_mass_root/README.md#2-pure-wilson-normalization-and-the-regular-flat-integral) to this rectangle, fix rooted site gauges and use the four constant Pauli rows and $d=9(V-1)$ transverse mean-zero coordinates. At each of the sixteen central flat orbits the rooted gradient cofactor in each color is $\det'\Delta_M/V$ by Fourier diagonalization and the normalized constant vector. Each of the twelve constant-coordinate columns has length $\sqrt V$. Thus the rooted Jacobian is $(16\pi^2)^{-3V-1} V^{9/2}(\det'\Delta_M)^{3/2}$. Integration of the $d$ nonconstant Gaussian coordinates supplies $(2\pi)^{d/2}(\det'\Delta_M)^{-9/2}g^d$. The temporal Fourier grid now has period $M$. Every nonzero momentum still has three transverse spacetime components per color and a strictly positive Hessian eigenvalue.

The exact constant-link plaquette action only depends on the periods through the number $V$ of copies of each plane. For longest constant row length $r$, the three remaining longitudinal coordinates are $r u_i$ and the six transverse coordinates have width $g/r$. The action bounds of the cited chart apply with constants depending on the rectangle. The annulus $\sqrt g<r<\delta$ supplies $g^6\,dr/r$. Gaussian integration over the six transverse coordinates, angular integration over $u\in[-1,1]^3$ and the color axis, the four longest-row choices, and the annulus's logarithmic width yield $16\pi^6/V^3$ per center after division by $g^6\log(1/g)$. The core has order at most $C_{M,N}g^{d+6}$. Off the centers the commuting flats retain four holonomy angles and two axis coordinates, and their normal dimension is $9V-3$. In Fourier space the nontrivial characters have a contracting homotopy given by contraction with the conjugate difference vector divided by its squared norm. The compact regular charts therefore cost at most $C_{M,N,\delta}g^{d+6}$. Subtracting a smooth weight's central value removes the annular logarithm by the extra factor $r+\|Y\|$, where $Y$ is the mean-zero coordinate. The Pfaffian has the same central value at all sixteen orbits. It is positive throughout this mass interval there by the thermal row product below. Multiplying the Jacobian, Gaussian integral, sixteen central angular residues and the Pfaffian gives (11).

## Two temperatures

Write $k$ for a periodic spatial momentum in the centered Brillouin zone. Let $E_\Delta$ and $E$ be respectively the nonnegative gauge and Wilson one-particle energies determined by
$$
 \cosh E_\Delta=1+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i),\qquad
 b=1+m+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i),\qquad
 2b\cosh E=b^2+1+\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i .
$$
The [thermal momentum factorization](../wilson_spin_winding/flat_review.md) gives
$$
 \det'\Delta_M=M^2\prod_{\substack{k\ne0\\\mathrm{spatial\ momenta}}}
      e^{M E_\Delta}(1-e^{-M E_\Delta})^2,\qquad
 P_m(1)=\prod_{k\,\mathrm{spatial\ momenta}}
       b^{3M}e^{3ME}(1+e^{-ME})^6 .
$$
Indeed the periodic temporal row product at $k=0$ omits the zero and equals $M^2$ by differentiating $x^M-1$ at one. Each other row follows by evaluating $x^M\mp1$ at $e^{-E_\Delta}$ or $e^{-E}$. For the gluino, the determinant of one four-spinor block is the square of the scalar Wilson bracket. Three adjoint colors and the oriented Majorana square root give its third power. This also proves positivity if $E=0$.

For $r=N/M\ge2$ (integer divisibility is unnecessary), the bulk factors cancel since $rM=N$. Denote the positive coefficient in the following limit by $C_{M,N}(m)$:
$$
\begin{aligned}
 \lim_{g\downarrow0}
 \left(\frac{g^3}{\log(1/g)}\right)^{r-1}\frac{Z(M)^r}{Z(N)}
 &= C_{M,N}(m)\\
 &=\frac{r^{9r/2}}{(2\pi)^{(r-1)/2}}
 \prod_{k\,\mathrm{spatial\ momenta}}
 \frac{(1+e^{-ME})^{6r}}{(1+e^{-NE})^6}
 \prod_{\substack{k\ne0\\\mathrm{spatial\ momenta}}}
 \frac{(1-e^{-NE_\Delta})^{6}}{(1-e^{-ME_\Delta})^{6r}} .
 \tag{12}
\end{aligned}
$$
In particular $r(9MN^3-3)-(9N^4-3)=-3(r-1)$, and $V^{3/2}M^{-6}=(N/M)^{9/2}$. Both powers enter (12). When $N=2M$, the inverse purity $Z(M)^2/Z(N)$ is exactly $z(M)^2/z(N)$ in (7). Since $\beta=4/g^2$,
$$
 \lim_{g\downarrow0}\frac{g}{\log(1/g)}
 \frac{Z(N/2)^2}{\beta Z(N)}=\frac{C_{N/2,N}(m)}4>0.
 \tag{13}
$$
At $m=0$ the original separated current pair is uniformly bounded after canonical rescaling by (1), since its spacetime Pfaffian is nonnegative. Equation (13) proves that the shorter-period sufficient bound for this pair fails on the same regulator in the weak-coupling-first limit.

There is a subsequent period limit of the coefficient. If $N/M\to r\in[2,\infty)$ with fixed finite $r$ and $Nm\to z\in\mathbb R$, replace $NE,NE_\Delta$ in (12) by $\sqrt{z^2+4\pi^2|n|^2},\,2\pi|n|$ and take the products over $n\in\mathbb Z^3$, omitting zero in the second product. Indeed $N k=2\pi n$, the two lattice dispersions converge at each fixed $n$, and $NE_\Delta,NE\ge c|n|$. For the gauge energy use $1-\cos k_i\ge 2k_i^2/\pi^2$ on the centered interval; for the Wilson energy use the positive-square formula for $2b(\cosh E-1)$ and compactness away from the origin. Both log-product tails on nonzero $n$ are bounded by $C_r e^{-c_r|n|}$, summable over the three-dimensional integer lattice. The isolated fermion row $n=0$ has $NE=N|\log(1+m)|\to|z|$. This establishes a finite strictly positive ordered coefficient. It gives no remainder estimate for $g^2=K_0/\log N$.

At zero mass and $r=2$, the limiting coefficient lies strictly between $1294154335$ and $1294154336$. To reproduce this enclosure, its zero-mode and prefactor together are $2^{15}/\sqrt{2\pi}$. For each nonzero $n$ the logarithm of the remaining factor is $6\log[(1+\operatorname{sech} x)\coth(x/2)]$ with $x=\pi|n|$. This is positive and bounded by $30e^{-x}$ since $\operatorname{sech} x\le2e^{-x}$ and $\log\coth(x/2)\le 2e^{-x}/(1-e^{-2x})$. The shell $\max_i|n_i|=j$ has $24j^2+2$ elements. Beyond $j=11$ the shell majorants decrease by a factor at most $4e^{-\pi}<1/5$, so the discarded logarithm is bounded by $38(24\cdot12^2+2)e^{-12\pi}$. [Enclosed finite product and direct rectangular determinants](verify_flux_current.py) · [Independent residue calculation](purity_review.md)

## A partition comparison that cancels the flat contribution

For a split at $t$ lattice steps with $2t,2(N-t)$ integers at least three, the quantity entering the two midpoint measurements in the [local current inequality](midpoint.md) is
$$
 \frac{\sqrt{Z(2t)Z(2N-2t)}}{Z(N)}\ge1.
$$
The lower bound is thermal Cauchy–Schwarz. Both the powers of $g$ and the logarithm in (11) cancel. For $s=t/N$, its weak-coupling limit is
$$
 [4s(1-s)]^{-9/4}
 \prod_{k\,\mathrm{spatial\ momenta}}
 \left[\frac{\sqrt{(1+e^{-2tE})(1+e^{-2(N-t)E})}}{1+e^{-NE}}\right]^6
 \prod_{\substack{k\ne0\\\mathrm{spatial\ momenta}}}
 \left[\frac{1-e^{-NE_\Delta}}
 {\sqrt{(1-e^{-2tE_\Delta})(1-e^{-2(N-t)E_\Delta})}}\right]^6 .
 \tag{14}
$$
The same summable bound gives a finite positive subsequent limit for $s$ tending to any point strictly between zero and one and $Nm\to z$. At $2t=N$ the comparison is identically one for every coupling. For other fixed time fractions, a bound along an interacting critical trajectory is open.
