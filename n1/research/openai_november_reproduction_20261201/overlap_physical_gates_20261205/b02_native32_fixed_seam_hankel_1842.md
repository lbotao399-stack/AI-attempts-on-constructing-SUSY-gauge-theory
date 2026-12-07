# B02: a new fixed-seam negative direction on isotropic 32⁴

This is a fixed **identity-seam** native Wilson-overlap Hessian, not a Haar-integrated reflection square at β=4log32. It uses a different pulse from the two-slot 2³×8 witness, whose directly padded identity-seam Hessian becomes positive. It keeps the actual AP shift and every spatial Bloch momentum.

Use plus-half times 1,…,5 with integer shape v=(-2,5,-1,-1,-1) in the homogeneous Cartan U₁ field, and the exact link-reflected minus times −2,…,−6. The seam boundary t=0,T−1 is unchanged. All infinitesimal fields are in the strict smooth collar. On the T=32 AP-grid p_j=(2j+1)π/T, put
\[
 f_{a;jl}=T^{-1}\sum_{u=1}^5v_u e^{i(p_l-p_j)u},\quad
 f_{b;jl}=T^{-1}\sum_{u=1}^5v_u e^{-i(p_l-p_j)(u+1)}.
\]
For each raw spatial momentum \(k=2\pi n/32\), let \(E=\sin k_1 I+i\gamma_1\cos k_1\), \(X_j=c_jI+i\gamma\cdot s_j\), \(c_j=\sum_i(1-\cos k_i)-\cos p_j\), \(s_j=(\sin k,\sin p_j)\), \(h_j=(c_j^2+|s_j|^2)^{1/2}\). The actual charged derivatives are \(f_aE,f_bE\). By disjoint time supports \(X_{ab}=Q_{ab}=0\). Define
\[
 Y_{jl}=(X_j^\dagger E+E^\dagger X_l)/(h_j+h_l),\quad
 U_{jl}=-Y_{jl}/(h_jh_l),\quad V_{jl}=E/h_l+X_jU_{jl},\quad
 W_j=(I-i\gamma\cdot s_j/(h_j+c_j))/2.
\]
The Sylvester mixed derivative yields
\[
 \begin{aligned}
 Z^{(1)}_{jl}&=\operatorname{Tr}\bigg[
 W_j\left(EU_{lj}+X_jY_{jl}Y_{lj}
         \left(\frac1{h_j^2h_l}+\frac1{2h_j^3}\right)\right)\bigg],\\
 Z^{(2)}_{jl}&=\operatorname{Tr}(W_j V_{jl}W_l V_{lj}),\\
 K_{jl}&=Z^{(1)}_{jl}+Z^{(1)}_{lj}-Z^{(2)}_{jl}.
 \end{aligned}
\]
The exact original log Pf mixed derivative per spatial site is \(32^{-3}\sum_{k,j,l} K_{jl} f_{a;jl} f_{b;lj}\). The charged derivatives both change sign in the other adjoint charge, leaving their product unchanged, cancelling the Majorana \(1/2\); the neutral derivative is zero. This is actual Wilson overlap polar differentiation, not finite differencing. Computational symmetry: sign of any spatial coordinate is conjugated away by its Clifford reflection, changing both derivative signs if it is the first coordinate; swapping axes 2/3 is likewise a spin rotation and optional sign. Thus the sum needs just \(0\le n_i\le16,\ n_2\le n_3\) with exact integer multiplicity.

## Extended-precision replay and conservative enclosure

With \(\gamma_i=\sigma_1\otimes\sigma_i,\gamma_4=\sigma_3\otimes I\), the IEEE extended-precision execution gave
\[
 32^{-3}\partial_{ab}\log p=-9.2661080607577008557\,10^{-5},
 \qquad \frac{32^{-3}\partial_{ab}\log p}{\|v\|^2}
       =-2.8956587689867815\,10^{-6}.
\]
The old pulse (1,−1) at times 1,2 gives +1.109169220493541723×10⁻⁴ per spatial site on the same grid.

On the executing platform numpy.longdouble has epsilon 2^-63 (unit roundoff 2^-64); the kernel uses corresponding extended complex arrays, no numerical matrix inverse. At the 64 table entries, compare each exact binary extended value (via its exact integer ratio) against 100-digit outward intervals for powers of \(z=\cos(\pi/32)+i\sin(\pi/32)\) built by successive positive radicals. Max comparison error was \(2.6762\,10^{-20}\); every entry is \(<\epsilon=2^{-61}\). Pulse phases use lookups via exact integer exponents modulo 64, not trig of rounded arguments. Other scalar input constants/Pauli entries are exact integers or dyadics.

For fixed 4×4 complex products, elementary roundoff of the four terms and conversion from Frobenius to operator norm gives \(64\epsilon\|A\|\|B\|\) on represented exact inputs. Use elementary scalar bounds for sums, square roots and positive real divisions. Exact \(1\le h_j\le9\) by Wilson stencil identity. Also \(h_j+c_j>1/400\): for \(c_j\ge0\) it is at least one, otherwise \(W_{\rm spatial}<1\), \(|c_j|\le1,\ h_j\le\sqrt 5,\ |\sin p_j|\ge\sin(\pi/32)\), and rationalize \((h_j+c_j)=|s_j|^2/(h_j-c_j)\). Thus \(\|W_j\|=\sqrt{h_j/[2(h_j+c_j)]}<20\). Exact \(\|E\|=1,\ \|Y\|\le1,\ \|U\|\le1/(h_jh_l),\ \|V\|\le2/h_l\).

A conservative forward envelope in units of \(\epsilon\) for the indicated evaluation order is
\[
\begin{array}{c|rrrrrrrrrr}
\text{quantity}&X&E&h&W&Y&U&V&Z^{(1)}&W_jV_{jl}&K\\\hline
\text{error}/\epsilon&20&8&250&6{\cdot}10^6&2500&4000&5{\cdot}10^4&
10^8&1.5{\cdot}10^7&7{\cdot}10^9
\end{array}
\]
Trace columns are absolute errors; matrix columns are operator-norm errors. The W bound uses \(|s|/(h+c)\le2\|W\|\) and \(h+c>1/400\) before bounding error in a ratio. The Y numerator has error \(<2000\epsilon\) via two products with X norm ≤9; denominator ≥2 and true Y norm ≤1 give the table. In Z1 the exact inner sum norm is ≤2.5 since \(h_j(1/(h_j^2h_l)+1/(2h_j^3))\le1.5\); the inner matrix error from Y,U terms is ≤\(2\cdot10^5\epsilon\). Z2 has each WV norm ≤40, so the displayed WV error, product rounding and trace factor 4 give ≤\(5\cdot10^9\epsilon\). For the pulse tables \(|f|\le10/32\), absolute error at most \(20\epsilon\) using the exact weights. The temporal sum over 1024 terms has total error ≤\(1.5\cdot10^{12}\epsilon\), including multiplication/traces and the elementary sequential-sum bound. The normalized weighted spatial sum and division cost less than another \(10^{12}\epsilon\), even with full grid cardinality and crude \(|K|\le6800\). Thus a rounded outward envelope of \(2\times10^{-6}\) on the unnormalized-by-\(\|v\|^2\) per-site Hessian retains strict negativity. These numerical bounds assume basic IEEE nearest operations at the stated extended precision, not hidden contraction to lower precision.

This identifies a different fixed-seam candidate on the actual isotropic grid. Neither this finite-grid sign nor the old one includes averaging over the actual physical seam posterior. The full physical asymptotic B02 gate and assessment remain open.
