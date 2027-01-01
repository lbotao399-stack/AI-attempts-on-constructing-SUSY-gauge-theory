# The exact Schur multiplier for an axial transverse wave

[Quadratic problem](WHITNEY.md) · [Constrained paths](TREE.md) · [Full signed logarithm](HARDSTEP.md) · [Verification](VERIFY.md)

Let \(i,j\) be distinct axes. Prescribe one real component
\(A_i=f\) with all other components zero. Assume \(f\) is invariant
under shifts along each axis except \(j\) and
\(f(x+e_j)+f(x-e_j)=(2-\lambda)f(x)\), \(\lambda>0\). Define
\[
   L(\lambda)=\frac{6\lambda}{32+\lambda}
                +\frac{5\lambda}{96+\lambda},\qquad
   r(\lambda)=\frac{1}{1+L(\lambda)} .
\]
The following identities are for the genuine **two-link**
constraint at \(s_x=2x+1\). Both orientations occur in the quadratic
forms. For every coarse test \(B\), writing \(G\) for the
[optimizing curvature](WHITNEY.md),
\[
  \langle G(A),G(B)\rangle =
       r(\lambda)\langle dA,dB\rangle,\qquad
  \min_{Da=A}\|da\|_2^2=r(\lambda)\|dA\|_2^2.
\]
See `AxialSchur.multiplier`, `cost` and `optimum` in
[AliasMinimal](ChargeLimit/AliasMinimal.lean). The result allows all
fine variations, without a symmetry constraint on the competitors.

## Solving on the sixteen sublattices

Take \(k,l\) the two remaining axes and write each fine site uniquely
as \(s_x+b\), \(b\in\{0,1\}^4\). For \(\sigma,\tau\in\{1,-1\}\)
put \(m=4-2\sigma-2\tau\). The scalar field in this parity sector
is
\[
 u_{\sigma\tau}(s_x+b)=
 \frac{\sigma^{b_k}\tau^{b_l}}{\lambda+4m+m^2}
 \begin{cases}
   (2+m) f(x), & b_j=0,\\
   f(x)+f(x+e_j), & b_j=1 .
 \end{cases}
\]
[AliasParity](ChargeLimit/AliasParity.lean) and
[AliasStencil](ChargeLimit/AliasStencil.lean) check the
neighbors in the periodic cells, including the backward step
across a cell boundary. Let \(v\) be the sum of all four sectors
multiplied by \(\lambda r(\lambda)/4\).

* The [two half-link values](ChargeLimit/AliasTrial.lean) are
  \(v(s_x)=v(s_x+e_i)=f(x)/2\). In fact \(v\) is invariant
  along \(i\).
* For the positive fine Laplacian, the [source](ChargeLimit/AliasSource.lean)
  sums to zero unless \(b_j=b_k=b_l=0\). At both surviving sites
  \(\Delta^*\Delta v=\lambda r(\lambda) f(x)\).
* Put \(a_i=v\) and set the other components to zero.
  [Summation by parts](ChargeLimit/AliasDivergence.lean)
  removes the divergence term and shows for **every** fine \(V\)
  \[
     \langle da,dV\rangle
       =2\langle V_i,\Delta^*\Delta v\rangle
       =r(\lambda)\langle dA,d(DV)\rangle .
  \]
  In particular the force vanishes on the whole vertical subspace.
  The projection theorem then identifies \(da=G(A)\).

## Consequence for the physical denominator

For the two real phases in [the finite experiment](WAVES.md),
\(\lambda_N=4\sin^2(\pi/N)\). The [wave specialization](ChargeLimit/AliasCost.lean)
gives \(B_N=r(\lambda_N) C_N\) with \(0<B_N<C_N\) at every \(N>1\).
Here \(C_N\) is the bare Wilson cost, and \(B_N\) uses the minimized
fine action in the same units. The [finite correction](ChargeLimit/AliasCorrection.lean)
satisfies
\[
   0<C_N/B_N-1=L(\lambda_N)
       \le \tfrac{23}{96}(2\pi/N)^2.
\]
Consequently the [integrated estimate](HARDSTEP.md) holds also
with \(B_N\) in place of \(C_N\), with a bounded error.
In particular [`AxialSchur.coefficient_limit`](ChargeLimit/AliasIntegrated.lean)
proves, for all diverging periods with \((45N^4)^{18}/\beta\)
bounded and positive coupling,
\[
   \frac{\beta}{\log N}
      \left(\frac{D_{\beta,N}}{B_N}-1\right)
     \longrightarrow \frac{2}{3\pi^2}.
\]
This is a statement about the constrained, integrated two-link step.
The formula for \(r\) uses the axial eigenwave hypothesis.
