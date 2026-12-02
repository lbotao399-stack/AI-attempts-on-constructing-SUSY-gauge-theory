# One-sphere marked contraction in the period-four link batch

For each independent seven-link star from WARD_N36_SECOND_LINK_BATCH, express the gauge exponent in unit quaternion coordinates as a central term plus \(\sum_{j=1}^6\beta(a_j+R_jy)\cdot x_j\), \(y\in S^3\), \(x_j\in S^3\), \(R_j\) orthogonal. Introduce commuting coordinate marks \(h_j\) (including \(h_0\) for the center). Then the complete generating integral is
\[
\int_{S^3} e^{(\beta a_0+h_0)\cdot y}\prod_{j=1}^6\Phi(\beta(a_j+R_jy)+h_j)\,dy,\quad
\Phi(v)=\sum_{k\ge0}\frac{(v\cdot v/4)^k}{k!(k+1)!}.
\]
Haar measure is probability measure. Derivatives in the original independent marks generate every coordinate monomial; their Grassmann coefficients stay in their original order, including the AP seam. This eliminates six real quadratures per local cluster without dividing by Pfaffians or discarding mixed marks. For gauge-only leaves, \(|a_j+R_jy|^2=|a_j|^2+1+2(R_j^Ta_j)\cdot y\) on the sphere, reducing each truncation to degree \(K\). At a fixed marked Taylor cutoff the central coordinate ring reduces to \(y_4\)-degree at most one by the sphere relation, so at degree \(D\) at most \(\binom{D+3}3+\binom{D+2}3\) coefficients remain per mark.

For any real leaf monomial \(M\) of sup norm at most one, truncate the exponential at degree \(2K+1\); \(|v|\le A\) gives the absolute bound
\[
\sum_{k>K}\Big(1+\frac A{2k+1}\Big)\frac{(A^2/4)^k}{k!(k+1)!}.
\]
Group the even and immediately following odd terms using \(|v\cdot x|\le A\) and the exact even Haar moment. At \(N=36\), \(A=86.01>24\log36\), \(K=150\), the bound is below \(2.6\cdot10^{-39}\): bound the tail geometrically from \(k=151\) with ratio \(A^2/(4\cdot152\cdot153)\). This is per leaf monomial, not the error of the full contraction. Multiply and combine with actual mark coefficients before making a global estimate.

If a positive polynomial \(\widetilde W\) relatively approximates the complete gauge factor \(W\), with \(|W/\widetilde W-1|\le\epsilon\), let \(\nu\) normalize \(\widetilde W\). A complete signed scalar \(F\) has \(|\nu((W/\widetilde W-1)F)|\le\epsilon\sqrt{\nu(F^2)}\). A negative upper bound for the resulting signed numerator certifies its sign; use the analogous positive lower bound on the physical partition separately if needed. With two histories use a joint relative approximation, e.g. error \(2\epsilon+\epsilon^2\) for a product of single-history weights. The remaining global contraction of these exact Haar moments was not performed.
