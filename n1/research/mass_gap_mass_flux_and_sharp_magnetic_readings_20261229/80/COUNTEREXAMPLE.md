# Why the measure cannot simply be changed

The implication in *EnergyUniformFull* is sound for its stated hypotheses. Lines 10–31 put one measure both in the trace and in the negative integral used by the recursion. *EnergyActualSelection* lines 11–35 repeat this and return one coupling. In Vacuum (17) and (24), the two measures are different. This note tests the two proposed direct instantiations with the **same original definition** of the supremum. It leaves open other reductions that change the variables or prove further estimates.

Write $I=[0,T]$, $J=[c,T]$, $1\le c<T$, $k>0$ an integer,
$\mathcal V_i=3^{4i}$, $\rho=3^{-4k}$,
$v_i=-\log r_i/\mathcal V_i$ and $u_i=\sup_J v_i$.
All shifts below have identical data. A single analytic scalar family will satisfy the moving-argument equality, the full-interval recursion, the inner signed trace, and uniform energy and deficit estimates, while violating both substitutions infinitely often.

## The example

We adapt the test in [the single-measure analysis](../../mass_gap_coincident_and_separated_ward_measurements_20261229/Energy/README.md). The small parameter below also keeps the normalized analytic growth bounded on any one prescribed complex disk. Fix $R>T$, an integer $M$ with $P=Mc>T$, and $\lambda>0$ with
$$
 \lambda c\,\cosh^2(\pi R/P)<4k\log 3 .
$$
Here $P$ denotes a real period in the example. With $j=\lfloor i/k\rfloor$, take
$$
 \phi(y)=\exp\{\lambda(y-T)\sin^2(\pi y/P)\},\qquad
 v_i(x)=\rho^j\phi(x-(j+1)c),\qquad
 r_i(x)=\exp(-\mathcal V_i v_i(x)),\qquad
 e_i(x)=v_i'(x)/(4\kappa),\quad \kappa=\pi^2/3 .
$$
Set $a_i=1,\ m_i=-e_i,\ H_i=H_0\ge0$. On $I$, $0<v_i\le\rho^j$, so $0<r_i\le1$ and the finitely many base periods have a common positive lower bound. Differentiation gives $r_i'=-4\kappa\,\mathcal V_i e_i r_i$. The derivative of the exponent in $\phi$ is
$$
 \lambda\big[\sin^2(\pi y/P)+(y-T)(\pi/P)\sin(2\pi y/P)\big].
$$
Hence $\sup_I |e_i|\le C(1+j)\rho^j\to0$. This gives the uniform upper and low-deficit estimates, and even compactness with limit $m_0=0,\ a_0=1$ along moving displacements and shifts. The deficit moment is constant in $i$.

All these analytic functions of the displacement are entire. On $|z|\le R$,
$$
 |v_i(z)|\le \rho^j\exp\{\lambda(R+T+(j+1)c)\cosh^2(\pi R/P)\}\le C_R .
$$
In particular taking scalar denominators $D_i=1$ and numerators $D_i^P=r_i$ gives zero-free functions with $|D_i^P|\le\exp(C_R\mathcal V_i)$ on that disk. The upper bound follows from $|\sin(s+it)|^2=\sin^2 s+\sinh^2 t$. Constant cutoff sequences realize the scalar quotient limits. This is a test of scalar implications only. No lattice law or current representation is claimed.

For $x\in J$, the shift $f(x)=x-c$ lands in $I$, and
$$
 v_{i+k}(x)=\rho\,v_i(x-c),\qquad r_{i+k}(x)=r_i(x-c).
$$
Thus $v_i(x-c)=v_i(x)-\int_{x-c}^x4\kappa e_i$ gives
$u_{i+k}\le \rho(u_i+4\kappa\int_I e_i^-)$.
Also $\left|\int_J4\kappa e_i\right|=|v_i(T)-v_i(c)|\le u_i$.

## Two failures at the same indices

Take $j=nM-1$ with $n\ge1$. The argument of $\phi$ is $x-nP$. Since $[c,T]\subset(0,P)$,
$\eta=\min_J\sin^2(\pi x/P)>0$. On $J$ the exponential factor is at most $e^{-\lambda nP\eta}$. Thus
$$
 u_i\le \rho^j e^{-\lambda nP\eta},\qquad
 \int_J e_i^-\le C(1+j)\rho^j e^{-\lambda nP\eta},\qquad
 v_i(0)=\rho^j,\qquad v_{i+k}(c)=\rho^{j+1}.
$$

* **Use $J$ for both.** For any fixed finite $C'\ge0$, the proposed upper bound $\rho(u_i+C'\int_J e_i^-)$ divided by $\rho^{j+1}$ tends to zero, whereas $u_{i+k}/\rho^{j+1}\ge1$. Even an eventual recurrence of this form fails.
* **Use $I$ for both.** The full trace has absolute value at least $\rho^j(1-e^{-\lambda nP\eta})$, larger than $u_i$ for all sufficiently large $n$. The ratio to $u_i$ is unbounded.

Both failures are compatible with the uniform convergence in Vacuum (23). They concern the route to it. The [two-interval proof](PROOF.md) retains the given supremum and proves the required bounds directly.
