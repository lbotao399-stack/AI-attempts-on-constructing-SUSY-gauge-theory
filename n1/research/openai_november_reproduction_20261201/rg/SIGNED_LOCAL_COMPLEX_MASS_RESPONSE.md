# Local complex mass-source response in the original signed units

Use the actual native histories on the strictly subcritical strip of [uniform angular restoration](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md). All outgoing gauges may be integrated; the conditional variant at a prescribed final gauge is also allowed when its last-noise smallness condition holds. Put \(A=D+\delta P_E\) on each history, with \(D\) the actual collapsed precision, \(E\) the original angular bad set, and \(A\) positive with \(\operatorname{Re}A\ge H=\theta W+c/\beta\). Do not redefine the angle flags after inserting a source.

For an array of complex onsite mass insertions \(z=(z_x)\), let \(Z(z)\) be the original signed retained-zero integral with \(D+\sum_x z_xP_x\), all transport and contact unchanged. The bound below uses \(\|z\|_1=\sum_x |z_x|\); it permits arbitrary support, not a fixed nonzero uniform mass displacement.

The site diagonal of \(H^{-1}\) is bounded by a depth-independent constant. Accordingly a Wick Pfaffian minor made of one-site charge pairs in the positive \(A\) representation costs at most a fixed factor per pair: write the inverse as \(H^{-1/2}\) times a contraction times \(H^{-1/2}\), and bound the minors by the Gram determinant inequality. A mass insertion at \(x\) is a sum of six canonical Grassmann pairs, each used at most once. With fixed angular history, the undivided expansion gives
\[
 \left|\frac{p(A+\sum_x z_xP_x)-p(A)}{p(A)}\right|
 \le \prod_x(1+C|z_x|)^6-1 \le e^{6C\|z\|_1}-1.
\]
The charge orientation is inherited from \(A\), and the numerator for complex \(z\) is the same Pfaffian polynomial, not a chosen square root on that complex domain.

Restore the \(E\) correction by expanding against the same \(A\), even at zeros of the original perturbed Pfaffian. In the expansion carry the six site pairs for the angular removal and the six marked pairs separately; repeated pairs give zero. A joint term is bounded by the product of its site factors, and terms in the restored-minus-auxiliary difference contain at least one angular removal. Its bound in angular vacuum units is therefore at most
\[
 e^{6C\|z\|_1}\,\mathbb E_+\big[(1+C\delta)^{6|E|}-1\big]
 \le C' e^{6C\|z\|_1-c'\beta^2}.
\]
Here \(\mathbb E_+\) is the actual angular law, and the last inequality is the product flag tail of the uniform restoration. The identical comparison holds for finitely many added fine-supported unit rows, with their original polynomial source coefficients and a constant per local row. For general unit rows use the weaker \(O(\beta^{1/2})\) per row and absorb the fixed polynomial in the angular remainder. These estimates also carry fixed bounded spectator factors, including smooth primitive tests.

Consequently there is a fixed \(r>0\) such that at each admitted depth and lattice size sufficiently large,
\[
 |Z(z)/Z(0)-1|\le 1/2,\qquad \|z\|_1\le r .
\]
For example choose \(e^{6Cr}-1\le1/4\) and then use the restoration bounds at \(z=0,z\), with the denominator \(Z(0)/Z_+=1+O(e^{-c\beta^2})\). A unique analytic normalized logarithm taking value zero at the origin follows on that ball. This gives uniform Cauchy derivative bounds for any supported source coefficient divided by the original \(Z(z)\) and for the derivatives of \(\log[Z(z)/Z(0)]\), with the cost of each prescribed direction proportional to its \(\ell^1\) norm. Moreover original-signed and positive-angular normalized local derivatives differ by \(O(e^{-c''\beta^2})\) on any smaller fixed source ball: subtract the two quotients, use the same uniform denominator lower bounds, and apply Cauchy to the uniformly small analytic difference. This validates local source response in the physical signed units rather than just response at a positive reference field.

The bound is not a summable spatial clustering estimate for these derivatives. In particular a uniform change of the bare Majorana mass has \(\ell^1\) cost \(V|\Delta m|\), and neither a physical mass trajectory nor its volume-uniform global slope follows. Those need connected covariance estimates (or a different mass transport identity), and the subcritical strip still does not reach the tuned pole.
