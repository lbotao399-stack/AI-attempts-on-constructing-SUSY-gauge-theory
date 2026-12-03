# Running negative bare mass still obstructs a flat odd-plane norm trial

For the [flat Wilson transfer comparison](ODD_MASSIVE_REAL_PLANE_OPERATOR_OBSTRUCTION.md), put \(x_i=1-\cos k_i\ge0,\ X=\sum_i x_i\) and \(a=1+m\). The dispersion numerator is \(m^2+2aX+2\sum_{i<j}x_i x_j\). The map \((m^2+2aX)/(2(a+X))\) is increasing for \(-1/2\le m\le0\), since \(2a^2-m^2>0\). Therefore
\[
 E(k)\ge E(0)=-\log(1+m)
\]
on every holonomy-shifted mesh. The neutral sector attains equality. In each shifted spatial color sector a nearest grid momentum has \(|k|\le\sqrt3\pi/N\); its \(\cosh E(k)-\cosh E(0)\) is \(O(N^{-2})\), so \(E_{\min,c}=E(0)+O(1/(|m|N^2))\) for \(m<0\), using \(\sinh E(0)\gtrsim |m|\).

In a one-slab canonical clock the real skew imaginary part has least singular value at least \(\sinh E(0)\) (a fixed half-slab clock changes the constant). By the odd-plane compression argument the operator leakage is at least this large. At \(m_N\sim-b/\log N\) it is of order at least \(1/\log N\), larger than the \(O(\log N/N)\) target for a long-arc norm comparison. This is a bound on the **bare flat** spatial transfer, not on the interacting renormalized gap or differences between thermally occupied many-body energies. It suggests dropping this particular unweighted supplier, not dropping the native weighted odd-norm program.
