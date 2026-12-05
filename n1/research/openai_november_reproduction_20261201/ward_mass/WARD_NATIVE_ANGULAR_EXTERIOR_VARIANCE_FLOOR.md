# Native lower bound on exterior angular variance in the projected signed direction

Keep the exact two-mark fixed-radii Haar geometry and completely integrated *coupled spectator pair* in WARD_NATIVE_COUPLED_PAIR_ANGULAR_HAAR. Let \(dt/2\) be the pure Wilson law of the relative marked orientation \(t\). Define the genuine conditional raw mean \(I(t)=E_W[F\mid t]\), actual \(a(t)=E_W[A\mid t]\), and \(\bar I=\int I(t)\,dt/2,\ a=\int a(t)\,dt/2\). Under the original absolute law the exterior angle marginal is \(a(t)dt/(2a)\), and \(E_\nu[R\mid t]=I(t)/a(t)\) for \(R=F/A\). No lower bound on \(a(t)\) or an assumed correlation with the signed marks is required.

For any fixed real contrast \(c\) write \(p(t)=c^TI(t)\), degree at most 5 by the native angular reduction. At the aligned exterior \(t=1\), the reproducing kernel of unit-probability Legendre polynomials gives
\[
 |p(1)|=\left|\int_{-1}^1 \sum_{\ell=0}^{5}(2\ell+1)P_\ell(t)\,p(t)\,{dt\over2}\right|
 \le 36\int_{-1}^1 |p(t)|\,{dt\over2}.
\]
The last inequality uses \(|P_\ell|\le1\) on the full unit interval, rather than assuming a bound across exteriors from the aligned fixture. Under the correct absolute angle law,
\[
 E_{\nu_t}\big|E_{\nu}[c^TR\mid t]\big|
 =\frac{1}{a}\int |p(t)|\,{dt\over2};
\]
if \(a(t)=0\), all its raw marks vanish and it contributes zero. Jensen therefore yields the strictly native lower bound
\[
 \frac{\operatorname{Var}_{\nu_t}\!\big(E_\nu[c^TR\mid t]\big)}
      {(c^T\bar I/a)^2}
 \ \ge\ \left(\frac{|p(1)|}{36\,|\bar p|}\right)^2-1,\qquad
 \bar p=c^T\bar I\ne0.
\]
This controls the scale of the missed between-exterior noise while assuming no bounds at all on the moving absolute mark.

Choose \(c=2B\bar I/a\) for the original physical quadratic form \(B\), so the normalization cancels and the denominator on the left is \((2q_B)^2\). Using the direct aligned 24-dimensional replay and the exact averaged angle rows, the directed-integer companion check certifies lower bounds
\[
 \frac{\operatorname{Var}_{\nu_t}(E_\nu[(2B\mu)^TR\mid t])}{(2q_B)^2} >
 \begin{cases}
 1.35\cdot10^{21}, & B=B_P,\\
 1.43\cdot10^{21}, & B=B_{\widehat\delta}.
 \end{cases}
\]
Here the cross means \(\bar I^TB I(1)\) are of magnitudes approximately \(1.083\cdot10^{-40},1.156\cdot10^{-40}\), although \(q_B a^2\) is of order \(10^{-53}\). The conditional angle component alone lower-bounds the full single-history variance on this fixed-radii fixture. Repeating inner draws from the accurately resolved spectator pair cannot remove it. This is a variance obstruction for naive sampling of the original projected signed direction, not a lower bound against analytic Haar integration, anti-correlated estimators or a correctly designed exterior change of measure. This fixed-exterior experiment gives no unconditional proof or score gate.
