# Every smaller mass and every charge threshold

We keep the normalization and the probe of
[Probability](probability.md). This argument improves on
the second moment in a different direction. It bounds
the **two pure coefficients separately** and gives a
sector bound with the actual mass power, simultaneously
for the whole positive interval below the probe. Nothing
in the finite argument below supposes symmetry, centering
or even divisibility by four.

## 1. A fixed pair of real evaluations

As in [Binding](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/binding.md)
put $R_*=\kappa_{\rm probe}/\beta_N$, $M=a_N R_*$,
$A=R_*^2 b_{20}$, $B=R_*^2 b_{02}$ and
$$
 \mathcal B(z)=A(e^{2z}-1)+B(e^{-2z}-1),\qquad
 H_m(z)=\mathbb E_{\pi_m} e^{z\nu/2}.
$$
For $0<m\le M$ take $u=(m/M)^2$ and call
$$
 \big|e^{-u\mathcal B(z)}H_m(z)\big|\le e^F                \tag{41}
$$
the residual test at $(m,z,F)$. The analytic input
is only needed at the indicated points for the
finite result. The equal-sign diagonal normalization
is the original one at each mass.

Apply the local tests and transport on the history at
$M$, giving $\pi_M(|\nu|\le J)\ge1/2$. Use the phase
samples there with tolerance $D\ge0$ as for (22).
The same positive Fejér sum gives
$$
 a+b\le K,\qquad a=\operatorname{Re} A,\quad b=\operatorname{Re} B,
 \qquad
 K=\frac{D-\log q}{1-\cos(2\tau)}\ge0 .
$$
See [`phase_cap`](TransportSeparate.lean).
Here the Lean choice is $q=1/(8(2J+1))$,
$n=8(2J+1)+1$, $\tau=\pi/(2n)$.

At $s=(\log 2)/2$ add the two tests $(M,\pm s,E)$.
Their **lower** real bounds follow from the window
alone. By [`lower_response`](TransportProbeFloor.lean)
$$
 H_M(\pm s)\ge\frac12 e^{-sJ/2}.
$$
For the **upper** bounds use (41). Since $e^{2s}=2$,
taking real logarithms gives
$$
 a-b/2\ge -L,\qquad b-a/2\ge -L,\qquad
 L=E+\log2+sJ/2 .
$$
Adding suitable positive multiples yields $a,b\ge-2L$.
Use $a+b\le K$ to obtain
$$
 |a|,|b|\le C=K+2L.                                       \tag{42}
$$
[`real_parts`](TransportSeparate.lean) proves this with
arbitrary complex $A,B$. The window bounds the location
of the index, in addition to giving a large atom. A large
atom at an unbounded location alone would not justify the
real lower bounds used here.

## 2. Two moving real evaluations

For **each** $0<m\le M$ put $t=\log(M/m)\ge0$.
The only further tests are $(m,\pm t,F)$. Now
$$
 u\le1,\qquad u e^{2t}=1,\qquad u e^{-2t}\le1 .
$$
Hence $|u(e^{\pm2t}-1)|\le1$. By (41), (42) and
the triangle inequality on the two real parts,
$$
 \begin{aligned}
 \mathbb E_{\pi_m}(M/m)^{|\nu|/2}
 &\le H_m(t)+H_m(-t)\\
 &\le 2\exp(2C+F)=P .
 \end{aligned}                                             \tag{43}
$$
This uses the original mass tilt identity. The extra
factor is an absolute exponential moment on the positive
mass law. No differentiation of a varying test or rare
conditional law is involved.

Consequently for every integer $n\ge0$ and $k\ge0$,
$$
 \begin{aligned}
 \pi_m(|\nu|>n)&\le P(m/M)^{(n+1)/2},\\
 \pi_m(|\nu|\ge4(k+1))&\le P\,u^{k+1}.
 \end{aligned}                                             \tag{44}
$$
There is a **common** $P$ for all these tails when $E,D,F,J$
are bounded independently of $m,N$. In particular the
sector $|\nu|=8$ costs at most $P u^2$, which is stronger
than a fixed exponential weight times $u$ as $u\to0$.
The $k=0$ estimate concerns $|\nu|\ge4$. To replace
this by $\nu\ne0$ one can separately use the bare index
theorem of [Statement](statement.md). Equation (22)
already gives the small-mass bound on that event
without a divisibility assumption in the finite calculation.

The Lean proof uses [the two exponential budgets](TransportMoving.lean),
[the absolute moment](TransportMaximal.lean),
[the exact power conversion](TransportPowerTail.lean)
and [`from_probe`](TransportSectors.lean). The conditional
statement `oneProbe` places the quantifier for the new mass
**after** the probe and its constants. It has no four-ray
premise at the new mass. The [joint conclusion](TransportAll.lean)
includes the separate fixed-ray asymptotic theorem.

## 3. Why the moving tests fit the original signed disk

Now suppose (7)–(8) of
[Binding](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/binding.md)
on the original signed disk of radius $r_N=c_*/\beta_N$.
Take $R_*$ small enough for that page. Its real tests at
$M$ with displacements $\pm s$ stay inside the disk,
as do the phase evaluations. The physical coordinates
for (43) are **exactly**
$$
 (R_*, R_* (m/M)^2),\quad (R_* (m/M)^2,R_*).
$$
Their products equal the product at the corresponding
diagonal. The entire $b_{11}$ term therefore cancels.
The larger coordinate never exceeds $R_*$. On the
fixed smaller disk take $L_R=C_R(R_*/r_N)^4$ and
$d=C_G(R_*/r_N)^2\le1/2$. The remainder ratio has
modulus at most $e^{2L_R}$ and the residual ratio is
at most $(1+d)/(1-d)$. Thus one can take
$F=2L_R+4d$ simultaneously for the entire interval.
The analogous calculation with $\sqrt2 R_*$ gives
a fixed $E$ for the probe. These bounds require the two
independent sign columns on the same massless background,
not just analytic control on a single diagonal.

## 4. The original complex pure coefficients

The following analytic consequences are written arguments.
Let $Z_0=Z[0,0]>0$ and
$$
 P_N(x,y)=Z[a_N x,a_N y]/Z_0 .
$$
Use the original ordered polynomial and the fixed
orientation. For $x,y>0$ the positive mass identity with
$m=a_N\sqrt{xy}$ and $z=\tfrac12\log(x/y)$ gives
$P_N(x,y)=P_N(\sqrt{xy},\sqrt{xy}) H_m(z)$.
In particular $P_N$ has **real** coefficients by
polynomial uniqueness on a real open rectangle. This
does not assume reflection of the extraction.

For clarity, the raw pure quadratics are even
nonnegative. On $x=\rho e^{i\theta},y=\rho e^{-i\theta}$
the normalized polynomial divided by its positive
diagonal is the characteristic function of $\nu/2$.
Use evenness of the original index (or the $4\pi$ period
for an arbitrary integer). Its Fourier coefficient at
frequency $2$ is the probability of $\nu=4$.
The raw unnormalized coefficient at this frequency is
$\rho^2[x^2]P_N+O_N(\rho^4)$ as $\rho\downarrow0$.
The same argument at $-2$ gives $[y^2]P_N\ge0$.
These limits are at **fixed cutoff**. No estimate on
the higher raw coefficients is needed.

From (7)–(8), $[x^2]P_N=b_{20}+[x^2]G$ and likewise
for $y$. Cauchy's formula on any fixed smaller circle
gives $|[x^2]G|+|[y^2]G|=O(r_N^{-2})$. The imaginary
parts of the extracted pure coefficients consequently
cost at most that amount. Combining with (42) gives
$$
 |b_{20}|+|b_{02}|+|[x^2]P_N|+|[y^2]P_N|=O(\beta_N^2).
                                                               \tag{45}
$$
Thus under the specified inputs the pure scalar in
[the Skellam comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source64_20261230/U13/U10-actual-global-index-character-Skellam-approximation-unpaid-pure-quadratic-scalar-dec30.md)
is bounded on the probe scale. No equality of the two
extracted coefficients was needed.

As a consequence **only the mixed quadratic** must be
removed to bound the empty partition on this disk.
For $Q_N(x,y)=e^{-b_{11}xy}P_N(x,y)$ the factorization,
(45) and $|G-1|\le1/2$ on a fixed shrink give constants
$c,C'>0$ with
$$
 |Q_N|+|Q_N^{-1}|\le C'
 \quad (|x|,|y|\le c/\beta_N).
$$
On half that polydisk Cauchy's inequalities give
absolute coefficient sums at most $4C'$ separately
for $Q_N$ and its reciprocal. This is a bound for the
**empty** source. An inserted source requires its own
absolute estimates with the same common scalar. Neither
the mixed extensive coefficient itself, a multi-field
moment nor a positive lower bound on the limiting chiral
condensate follows from (45).

[Singular histories](singular.md) gives the positive
kernel-stratum formula, a local charged Hessian bound
and the leading term with uniform remainder.
