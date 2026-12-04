# Dimension-minimal full-sphere extraction of native one-link source rows

Let \(P(q_0,q_1,q_2,q_3)\) be any native *raw* bordered-cofactor row, of total degree \(\le d\) on unit quaternions; the complete rows in the documented one-link setup use \(d=26\). Recover its restriction to the entire sphere, not just selected circle frequencies. The method needs \((d+1)(d+2)(2d+3)/6\) evaluations, exactly 6930 for \(d=26\). All evaluation quaternions can be rational, with no division by the Pfaffian, and the same evaluations yield every available weighted source row. The arithmetic coefficients live in \(\mathbb Q(i)\) for rational rows; algebraic or outward inputs may use the same linear transform with adequate precision.

## Hopf coordinates and radial degree

Choose positive rational \(r,s\) with \(r^2+s^2=1\) and \(r\ne0\ne s\). In complex notation set \(q_0+iq_1=rz,\ q_2+iq_3=sw,\ |z|=|w|=1\), with rational circle coordinates for each \(z,w\). Expanding in the two complex coordinates and their conjugates yields the unique representation
\[
P|_{S^3}=\sum_{|m|+|n|\le d}
 z^m w^n r^{|m|}s^{|n|} H_{mn}(r^2),\qquad
 \deg H_{mn}\le\left\lfloor(d-|m|-|n|)/2\right\rfloor .
\]
Indeed excess powers pair into \(r^2,s^2=1-r^2\); conversely every listed basis monomial is such a polynomial restriction. Angular Fourier uniqueness for every interior radius, then polynomial uniqueness over an interval, proves independence. For a real row \(H_{-m,-n}=\overline{H_{mn}}\). Rational nodes use \(r=(1-u^2)/(1+u^2),s=2u/(1+u^2)\) for distinct rational \(0<u<1\), and rational unit circle parameters \((1+it)/(1-it)\) for finite distinct rational \(t\).

## Optimal angular sample set

Order Laurent exponents \(0,1,-1,2,-2,\dots\). At an angular step allowing \(|m|+|n|\le D\), use indices
\[
 \mathcal I_D=\{(a,b):\lceil a/2\rceil+\lceil b/2\rceil\le D\}
\]
and evaluate on pairs \((z_a,w_b)\) with two lists of distinct unit-circle nodes. Define \(L_a(z)=z^{-\lfloor a/2\rfloor}\prod_{h<a}(z-z_h)\), and \(M_b\) similarly. The monomials of \(L_a\) are exactly within the first \(a+1\) exponents (possible zero coefficients do not matter), with a nonzero coefficient at the newly added exponent: this is the leading coefficient for odd \(a\), and the nonzero constant of the product for even \(a\) before the Laurent shift. Thus the \(L_a M_b\) with indices in this lower set form a basis. Their evaluation matrix is triangular in any linear extension of coordinatewise order, with nonzero diagonal. One can interpolate in \(z\) along each fixed \(w_b\), gathering prefix Newton coefficients, then in \(w\) for each fixed \(a\), since each slice of the lower set is a prefix. Only after both Newton transforms are complete, convert each axis separately to Laurent coefficients in coefficient space. Converting the first axis directly on the truncated data rows before the second Newton transform would mix terms supported at higher indices and is incorrect. The slice has size \(1+2D(D+1)\); arithmetic work can be \(O((1+D)^3)\) using quadratic one-dimensional prefix operations, not generic dense matrix elimination.

## Adaptive-by-degree but preassigned radii

Take \(\lfloor d/2\rfloor+1\) distinct fixed radii \(t_j=r_j^2\), using \(D_j=d-2j\) at radius \(j\). Keep the Newton interpolants of the radial coefficients based on radii \(0,\ldots,j-1\), with a coefficient complete after degree+1 evaluations. At step \(j\), subtract the angular contributions of all *completed* coefficients: the remaining angular support is exactly contained in \(|m|+|n|\le D_j\) independent of the data. Extract these angular coefficients, divide by the known nonzero \(r_j^{|m|}s_j^{|n|}\), then append a Newton radial coefficient by subtracting the prior interpolant value and dividing by \(\prod_{h<j}(t_j-t_h)\). This closes each radial polynomial after its prescribed number of points. The sum of angular sample counts is
\[
 \sum_{j=0}^{\lfloor d/2\rfloor}(1+2D_j(D_j+1))
 =\frac{(d+1)(d+2)(2d+3)}6 .
\]
This is also the dimension of real sphere restrictions: \(\binom{d+4}4-\binom{d+2}4\), subtracting degree-\(\le d-2\) multiples of \(\sum q_a^2-1\). Hence no smaller evaluation set identifies arbitrary real restrictions in this degree class. Total angular transform cost with the prefix method is \(O((1+d)^4)\) arithmetic operations, excluding native evaluations, residual formation and bit growth. Residual formation can use separable sums over the original two-angle index set, instead of evaluating every Fourier mode independently at every sample. The checker uses the two prefix transforms and a simple direct residual evaluation; it is not a native performance measurement.

The exact replay made 14,431 checks, including dense angular/radial fixtures of degrees zero through eleven and a sparse degree-26 fixture sampled at all 6,930 nodes. For finite-field replay use a field with \(i^2=-1\), avoiding vanishing radii, repeated nodes and zero denominators; a modular replay does not itself give a characteristic-zero interval. For important row enclosures, centers and radii may be propagated separately through the fixed linear inversion, taking entrywise absolute values on the interval radius. Rational unisolvence proves no singular pivots in characteristic zero, not small condition numbers. Tilted Haar moments from the recovered coefficients use angular orthogonality or coefficient conversion to quaternion monomials and the documented sphere moments; the Wilson tilt in a rotated coordinate system must still be included. This is an extraction algorithm, not a measurement on the physical \(N=36\) fixture, an ambient sampler mixing result, or score credit.
