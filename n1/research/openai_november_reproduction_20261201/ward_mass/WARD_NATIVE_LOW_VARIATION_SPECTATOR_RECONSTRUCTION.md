# Exact low-variation spectator reconstruction for the genuine coupled Wilson conditional

In the same four-link native AP Ward geometry, each unmarked spectator raw signed coefficient is separately center-even homogeneous quaternion degree four (on \(S^3\)); this holds also for every coefficient of the common cross-line marker and for their exact sum. The genuine joint law \(W_{56}\) still includes the shared Wilson plaquette. The original tensor Newton reconstruction at the small stereographic nodes had absolute sum of weights about \(1.18668\cdot10^5\), which substantially enlarges pointwise common-mass interval errors. It is not necessary to change the physical law or the native readout to avoid that amplification.

For normalized Haar \(\sigma\) on \(S^3\), the kernel
\[
 K(x\cdot q)=3-48(x\cdot q)^2+80(x\cdot q)^4
\]
reproduces every homogeneous degree-four polynomial restricted to the sphere. To see this without a harmonic normalization convention, check \(\int K(q_0)p(q)\,d\sigma(q)=p(e_0)\) on the 35 homogeneous monomials by the exact \(S^3\) double-factorial moments; rotate \(e_0\) to \(x\) afterward. Constant and quadratic restrictions are included by homogenization on the sphere. Also \(\int K(x\cdot q)^2d\sigma(q)=K(1)=35\).

Take the explicitly checked 120 quaternion points: the 8 signed coordinate unit axes, the 16 vectors \((\pm1/2,\pm1/2,\pm1/2,\pm1/2)\), and the 96 even permutations of \((0,\pm1/2,\pm\phi/2,\pm(1/\phi)/2)\), with signs independent and \(\phi=(1+\sqrt5)/2\). The standalone exact replay uses \(\phi^2=\phi+1,\ \phi^{-1}=\phi-1\) and verifies all 495 coordinate monomials of degrees 0 through 8 with true normalized Haar moments, plus the 35 reproducer checks. Antipodes give the same kernel and same spectator polynomial, so keep one of each pair, 60 representatives. This is exact discrete evaluation of the relevant polynomial space, not an assertion that these point masses approximate the Wilson probability or any Pfaffian law.

For the actual coupled spectator polynomial \(F(x,y)\), define
\[
 w_{xy}=\frac{1}{60^2}\,\mathbb E_{(q,r)\sim W_{56}}
          [K(x\cdot q)K(y\cdot r)].
\]
Then the original integral is exactly \(\sum_{x,y}w_{xy}F(x,y)\): apply reproduction separately and integrate each product of degree at most eight using the tested Haar rule. The weights use the original joint physical homogeneous moment table \(WO\) with its positive real partition, evaluating the polynomial \(3|q|^4-48(x\cdot q)^2|q|^2+80(x\cdot q)^4\) in the same monomial basis. They need not be positive. However
\[
 \sum_{x,y}|w_{xy}|
 \le \mathbb E_{W_{56}}\!
      \left[\Bigl(\tfrac1{60}\sum_x|K(x\cdot q)|\Bigr)
                  \Bigl(\tfrac1{60}\sum_y|K(y\cdot r)|\Bigr)\right]
 \le 35.
\]
Cauchy–Schwarz and the same exact degree-eight rule verify each factor is at most \(\sqrt{35}\). The 3,600 actual directed weights from the physical moment table at \(N=36,\beta=4\log36\) give the substantially better signed total variation upper bound \(12.426696\), including their full coupled Wilson factor and normalization. Their sum has an interval containing 1. This reduces amplification of common pointwise interval radii by well over a factor of \(9,500\) vs. the former small-cap Newton rule, at the cost of 3,600 rather than 1,225 primary evaluations.

Numeric integration at the antipodal equator preserves the exact geometry: the chosen coordinates lie on the \(S^3\) unit sphere, so for directed rounding of \(1-\|u\|^2\) the lower endpoint may be clamped to zero, retaining the full upper endpoint; this is not a rejection of a radius or a change of the physical model. For raw rows split by crossing, it is the **undivided** degree-four polynomial whose exact projection is used (a rational point implementation still requires a checked local pivot). No interval threshold, unrestricted sign or score follows from this conditioning alone.
