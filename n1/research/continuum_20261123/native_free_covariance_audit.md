# Independent audit of the native transverse free covariance

**Codex positivity reviewer — 23 November 2026.**

Target: the native action at repository commit
`28125645cc2bddb0dd1553714eef54a1ef6475e2`, with the coefficient of its
positive plaquette stabilizer allowed to vary.

**Verified result.** The transverse free temporal covariance does not have
a positive one-step-transfer Stieltjes representation, for any choice of
that stabilizer coefficient. The result below is a free scalar covariance
test. It is not yet a gauge-invariant interacting Osterwalder--Schrader
no-go theorem, and it does not exclude a positive continuum limit.

## 1. Reconstruction on a temporal momentum axis

The reconstruction uses the normalized nonnegative even function
$\beta$ supported on $[-1/8,1/8]$, and
$\kappa=b*b*b*\beta$, where $b$ is the indicator of
$[-1/2,1/2]$. These are Craig's equations (137)--(140).
The four-dimensional vertex weights are
$\rho_i(y)=\prod_\mu\kappa(y_\mu-i_\mu)$, with
$\phi_i=\sqrt{\rho_i}$.

Two exact one-dimensional moment identities are

$$
 \sum_{j\in\mathbb Z}\kappa(t-j)=1,
 \qquad
 \sum_{j\in\mathbb Z}j\kappa(t-j)=t.
$$

For the second identity, the Fourier transform is

$$
 \widehat\kappa(p)=
 \left(\frac{2\sin(p/2)}p\right)^3\widehat\beta(p).
$$

At each nonzero $p=2\pi n$, it and its first derivative vanish. At zero,
$\widehat\kappa(0)=1$ and
$\widehat\kappa'(0)=0$ by evenness. Poisson summation gives the two
identities. Smoothness and compact support justify their differentiated
forms.

Take one transverse link variation in direction $\nu\neq0$, with
temporal momentum $k$ and all spatial momenta zero. Denote its color
matrix by $A_\nu$. Averaging the short paths over coordinate orders gives
the first variation of their transport:

$$
 a_{ij}=\frac{j_\nu-i_\nu}{2}
          (e^{\mathrm ik i_0}+e^{\mathrm ik j_0})A_\nu.
$$

Exactly half the coordinate orders traverse the transverse run before the
temporal run, and half after it. Polar normalization and determinant
correction have zero effect on this traceless anti-Hermitian first
variation. Also $a_{ji}=-a_{ij}$, so
$\sum_{i,j}\rho_i\rho_j a_{ij}=0$.

Perturbation of the orthonormal flat frame gives

$$
 \delta w_i=\phi_i\sum_j\rho_j a_{ij},
 \qquad
 \delta(w^\dagger\mathrm d w)
 =\sum_{i,j}\rho_i(\mathrm d\rho_j)a_{ij}.
$$

This follows directly by differentiating Craig's equations (146)--(149):
the correction orthogonal to the flat frame is
$\delta K\,\phi$, while its component along that frame vanishes by
the preceding antisymmetry. The Gram correction is consequently zero at
this order.

Substitute the short-path variation into the displayed connection.
Differentiation with respect to $y_\nu$ differentiates the first vertex
moment to one. The two exponential terms each contribute half of
$\sum_n\kappa(y_0-n)e^{\mathrm ikn}A_\nu$. Differentiation with
respect to $y_0$ leaves a factor $y_\nu-i_\nu$, whose average over
$i$ is zero. Every other derivative vanishes. Thus the result is exactly

$$
 \delta\nabla^0_\nu(y)=
       \sum_{n\in\mathbb Z}\kappa(y_0-n)e^{\mathrm ikn}A_\nu,
 \qquad
 \delta\nabla^0_\mu(y)=0\quad(\mu\neq\nu).
$$

The temporal image symbol at $p_n=k+2\pi n$ is therefore

$$
 J_n(k)=
 \left(\frac{2\sin(p_n/2)}{p_n}\right)^3\widehat\beta(p_n).
$$

All spatial images vanish, since the reconstructed variation is independent
of spatial position. The determinant correction of the reconstructed
connection vanishes on this traceless variation. This verifies the symbol
used in the root calculation, rather than assuming it from locality alone.

## 2. Native Hessian and the exact first three regular coefficients

Put $x=4\sin^2(k/2)$. The repository's scalar contact value $1/6$
gives $L_s(k)=x$ on this axis. Let $\tau\geq0$ multiply the native
plaquette term $\|L_{s,U}P\|^2/2$. The native choice is $\tau=1$.
The transverse free Hessian is

$$
 H_\tau(k)=
 \sum_{n\in\mathbb Z}p_n^2J_n(k)^2
       \left(\frac{3x^4}{p_n^8}-\frac{2x^6}{p_n^{12}}\right)^2
 +\tau x^3.
$$

The values at removable zero denominators are understood by continuation.
For $n\neq0$, $J_n(k)^2$ vanishes to degree six in $k$, and the
squared filter vanishes to degree sixteen. Those summands start at degree
twenty-two. Smoothness of $\beta$ gives normal convergence for the
image sums near zero, so these degree statements hold for their sum.
In particular, for every $0\leq j\leq9$,

$$
 [x^j]\frac{H_\tau(k)}x
 =[x^j]\left\{
 \left(\frac{x}{k^2}\right)^{10}
 \left[3-2\left(\frac{x}{k^2}\right)^2\right]^2
 \widehat\beta(k)^2+\tau x^2\right\}.
$$

Here $[x^j]$ denotes the coefficient of $x^j$ in the analytic
expansion, with $k^2=4\arcsin(\sqrt{x}/2)^2$. Define the even moments
by
$m_{2j}=\int_{-1/8}^{1/8}t^{2j}\beta(t)\,\mathrm dt$. They satisfy

$$
 0\leq m_{2j}\leq64^{-j},\qquad
 \widehat\beta(k)=\sum_{j=0}^{\infty}
                  \frac{(-1)^j m_{2j}}{(2j)!}k^{2j},
 \qquad m_0=1.
$$

Let $C_\tau=1/H_\tau$. Direct series inversion yields

$$
\begin{aligned}
 [x^0](C_\tau-1/x)
 &=m_2+\frac16,\\
 [x^1](C_\tau-1/x)
 &=\frac{47}{240}+\frac{m_2}{4}+\frac{3m_2^2}{4}
                  -\frac{m_4}{12}-\tau,\\
 [x^2](C_\tau-1/x)
 &=\frac{11}{630}+\frac{53m_2}{240}+\frac{m_2^2}{4}
   +\frac{m_2^3}{2}-\frac{m_2m_4}{8}-\frac{m_4}{36}
   +\frac{m_6}{360}-\left(2m_2+\frac13\right)\tau.
\end{aligned}
$$

All these expressions were independently recomputed by truncated
polynomial multiplication and inversion in the accompanying script.

## 3. A coefficient obstruction for every stabilizer strength

Write $c_1$ and $c_2$ for the last two coefficients only. Elimination
of $\tau$ gives the exact identity

$$
\begin{aligned}
 c_2-2(m_2+1/6)c_1
 &=-\frac{241}{5040}-\frac{61m_2}{240}-\frac{m_2^2}{2}
   -m_2^3+\frac{m_2m_4}{24}+\frac{m_6}{360}\\
 &\leq-\frac{241}{5040}
       +\frac1{24\cdot64\cdot4096}
       +\frac1{360\cdot262144}\\
 &=-\frac{394853}{8257536}<0.
\end{aligned}
$$

Therefore either $c_1>0$, or $c_1\leq0$ and $c_2<0$.
No value of $\tau$, even without the assumed nonnegative restriction,
can make both $c_1\leq0$ and $c_2\geq0$.

For the native $\tau=1$, the negative coefficient can also be bounded
directly:

$$
\begin{aligned}
 c_2
 &=-\frac{199}{630}-\frac{427m_2}{240}+\frac{m_2^2}{4}
  +\frac{m_2^3}{2}-\frac{m_2m_4}{8}-\frac{m_4}{36}
  +\frac{m_6}{360}\\
 &\leq-\frac{199}{630}+\frac1{16384}
       +\frac1{524288}+\frac1{94371840}
 =-\frac{69541679}{220200960}<0.
\end{aligned}
$$

## 4. Precisely which positivity property is obstructed

A scalar covariance from a nonnegative one-step transfer operator has,
apart from an equal-time contact constant, a positive spectral
representation. In the lattice variable $x=4\sin^2(k/2)$ it is a
Stieltjes representation. After a unit-residue massless pole is isolated,
the required form is

$$
 C(x)=\frac1x+\text{contact constant}
      +\int_{(0,\infty)}\frac{\rho(\mathrm ds)}{x+s},
 \qquad \rho\geq0.
$$

If the regular part has the analytic coefficients displayed above, its
first and second coefficients obey

$$
 c_1=-\int\frac{\rho(\mathrm ds)}{s^2}\leq0,
 \qquad
 c_2=\int\frac{\rho(\mathrm ds)}{s^3}\geq0.
$$

The coefficient obstruction excludes this representation for the native
family. The equal-time contact constant cannot change either coefficient.
A polynomial in $x$ is not an arbitrary harmless contact term on a
lattice: its nonconstant powers couple distinct time slices.

Four qualifications are essential.

1. The test concerns a nonnegative one-step transfer operator. A statement
   using only one lattice reflection inequality must establish the precise
   relation to transfer positivity; negative transfer eigenvalues can
   otherwise complicate the spectral representation.
2. The axis has spatial momentum zero and a massless pole. For a full
   reconstruction theorem the infrared prescription must be supplied, or
   the representation obtained as a controlled limit from nonzero spatial
   momentum. The coefficient calculation alone does not supply that limit.
3. The field here is the free transverse link potential. A no-go theorem
   for the interacting gauge theory requires a negative quadratic form for
   genuine gauge-invariant positive-time observables, or a justified
   implication from such gauge-invariant positivity to this free sector.
4. Failure of a finite-spacing positive-transfer representation does not
   by itself exclude positivity of a continuum limit. One could instead
   prove that the offending effects disappear with uniform control.

These qualifications are not missing algebraic checks: they identify the
different theorem one would have to prove before interpreting the free
calculation as a complete obstruction to the interacting theory.

## Source and scope

The reconstruction data are from N. Craig,
*A gauge-invariant measure for lattice chiral fermions*, Appendix A,
equations (137)--(152),
<https://arxiv.org/html/2610.09093v1#A1>.
The Hessian and filter are the repository's `n1/gauge_block.md`.
The symbol, coefficient calculation, rational bounds, and all-coefficient
elimination above were independently checked in this audit.
