# Native free AP ordered contact extension for the balanced odd blade

Keep the massless fixed-identity Wilson–Majorana AP Fock transfer and the original one-point three-color Clifford blade from AP_NATIVE_FREE_ORDERED_COLLISION_THRESHOLD. This is a fixed free gauge history, with no Gauss projection and no change of AP signs. Let \(a=1/N\), \(H_N\) the physical free Fock Hamiltonian with ground energy zero, \(L=T/2\) the reflected half-length, and \(U_N=N^{9/2}i p_1p_2p_3\). With \(U_N(t)=e^{tH_N}U_Ne^{-tH_N}\), its original balanced odd partner is, up to the fixed conventional overall phase that makes the partner Hermitian,
\[
 W_N(t)=\frac{U_N(t+a/2)-U_N(t-a/2)}a
       =\int_{-1/2}^{1/2}\partial_t U_N(t+a\theta)\,d\theta.
\]
Keep that same overall phase for each insertion. Work on the strict same-side ordered strip \(d=t_1-t_2=ra>0,\ s=t_2\), with both endpoint times in a compact interior subset of \((0,L)\). The test \(f(s,d)\) is smooth up to \(d=0\). Choose a fixed smooth scalar \(\rho(d)\) that is one near zero and supported sufficiently close to zero that the subtraction terms stay a positive distance from the reflection planes. The normalizing partition is the original AP \(Z_N=\operatorname{Tr}e^{-2L H_N}\). Free positive-time histories have reflected norm given by the Hilbert–Schmidt norm of their half-transfer divided by \(\sqrt{Z_N}\). Contact subtraction is done before taking that norm, by subtracting a vector/operator at the same half-transfer.

## Exact channel and counterterm formula

Rescale each local \(p_c\) by \(N^{3/2}\) and Wick order using the free Fock vacuum. Colors differ, so only equal-color cross contractions occur. Index a channel by the subset \(I\) of cross-contracted colors, \(j=|I|\); keep its original CAR and phase sign. At the two shifted times \(t_1=s+d+a\theta,\ t_2=s+a\phi\), the shifted separation is nonnegative for every original \(r\ge1\). For a tuple of the contracted momenta let \(E=\sum_{n\in I}\omega_N(n)\), \(\omega_N(n)=N E_N(2\pi n/N)\). The contracted coefficient of the product before the two derivatives is proportional to \(e^{-E(d+a(\theta-\phi))}\), with exactly the native momentum weights (in the pairwise combined momentum basis, a fixed degeneracy factor for each pair). Denote the normal product of the \(2(3-j)\) uncontracted fields at the two shifted times by \(B_I(t_1,t_2)\). The original two derivatives are **exactly**
\[
  e^{-a(\theta-\phi)E}e^{-dE}
  (\partial_{t_1}-E)(\partial_{t_2}+E)B_I(t_1,t_2).
\]
In particular vacuum \(j=3\) gives \(-E^2\) before the fixed balanced phase. There is no approximation of the two short balanced clocks; \(a|\theta-\phi|E\) is uniformly bounded over the full Brillouin zone.

Expand the derivative polynomial as a sum of \(E^b D_bB_I\) with \(D_0=\partial_1\partial_2,\ D_1=\partial_1-\partial_2,\ D_2=-1\). For \(j\ge1\) set \(m_{j,b}=3j+b-1\). In each channel replace the factor
\[
 F(s,d)= f(s,d)\,(D_bB_I)(s+d+a\theta,s+a\phi)
 \quad\text{by}\quad
 F_{\rm sub}(s,d)=F(s,d)-\rho(d)\sum_{k=0}^{m_{j,b}}
                      \frac{d^k}{k!}\partial_d^kF(s,0).
\]
Do not subtract \(j=0\), which has no momentum loop. This is precisely a contact counterterm: the linear functional on test functions removed here is supported on \(d=0\), since every summand is a linear combination of \(\partial_d^\ell f(s,0)\). The explicit coefficient for the \(k\)-jet at fixed tuple and shifts is the finite original-lattice moment
\[
 \frac{E^b e^{-a(\theta-\phi)E}}{k!}\,
     a\sum_{r\ge1}(ra)^k\rho(ra)e^{-raE}.
\tag{CT}
\]
Use this coefficient in the original summation over contracted momenta, \(a\sum_s\) center clocks, and exact \(\theta,\phi\) integration. It includes the original first lattice lag; it is not a continuum replacement of its large-energy sum. No inverse for the massless zero block is needed, since \(\rho\) is compactly supported. Powers \(E^0\) at zero are interpreted as one.

Equivalently, the contact operator can be taken at a **single clock** \(s\) already at finite \(N\): in each \(\partial_d^kF(s,0)\), replace the normal product of shifted external fields by its **joint shift Taylor polynomial** about \((s,s)\) through total order \(m_{j,b}-k\) in \(a\theta,a\phi\). Integrate these polynomial coefficients against (CT). This prescription has literal same-clock Wick time jets in every subtraction, with uniform difference \(O(a(1+|\log a|))\) in the half-transfer norm, proved below. The jets are lattice time derivatives of the exact original free evolution. No assertion of finite spatial support for \(H_N\) or its lattice time derivatives is required; the contraction statement is at the specified spatial point.

## Uniform Hilbert–Schmidt bound and limit

Use one-mode linear coefficients bounded after the \(N^{3/2}\) rescaling. The exact free dispersion gives, for centered integer representatives \(n\), \(\omega_N(n)\ge c\|n\|_\infty\), \(\omega_N(n)\le C/a\), and \(\omega_N(n)\to 2\pi|n|\) at fixed \(n\). Constants below may depend on a common interior support buffer \(\eta>0\), on \(f,\rho\), and fixed jet order, not on \(N\). In a normal-ordered mode monomial write the creations first, \(C\), and annihilations second, \(A\). Then \(e^{-LH_N}CA=e^{-L\sum_{\rm creations}\omega}C e^{-LH_N}A\). Multiplying by all Euclidean phase factors between clocks \(\eta\) and \(L-\eta\) leaves a factor at most \(e^{-\eta\sum_{\rm ext}\omega}\). Individual mode operators have norm at most one and \(\|e^{-LH_N}\|_2=\sqrt{Z_N}\) is uniformly bounded by the dispersion and the finite spin/color multiplicity. Time derivatives add only powers of the external energies. Thus the sum over all external indices is absolutely convergent in Hilbert–Schmidt norm, uniformly, with any fixed number of external time derivatives. The same proof works at the shifted times and intermediate times in Taylor estimates with, for all small \(a\), a smaller common interior buffer.

For \(r\ge1\) the internal exponential shift factor is bounded by \(e^{3C}\). Split \(d\) into a neighborhood on which \(\rho=1\), and its complement in a fixed bounded support. On the first, Taylor gives a bound \(C d^{m_{j,b}+1}\) times the exponentially damped external coefficient just proved. On the complement the same bound follows by increasing the constant since \(d\) is bounded below, with all time supports interior. For \(E>0\) and \(Ea\le3C\) the exact geometric bound
\[
 a\sum_{r\ge1}(ra)^q e^{-raE}\le C_q E^{-q-1}
\]
holds for any nonnegative integer \(q\). Hence after inserting \(q=m_{j,b}+1=3j+b\) the remaining internal tuple bound is \(C E^{-(3j+1)}\). Internal tuples in a dyadic shell in \(3j\) coordinates number \(O(R^{3j})\), so the tail is summable with an \(O(1/R)\) dyadic bound. The all-zero tuple is harmless by bounded support at \(E=0\). When \(j=0\) there is no internal sum, and the same external heat bound gives an ordinary Riemann limit without a subtraction.

For the literal same-clock version, estimate the total coefficient of the \(k\)-jet in absolute value with the same geometric bound (before subtraction). For nonzero \(E\) it is an internal sum of \(O(E^{b-k-1})\), truncated at \(\|n\|_\infty=O(1/a)\). Dyadic summation is \(O(a^{-(m_{j,b}-k)})\) if \(k<m_{j,b}\), and \(O(1+|\log a|)\) for \(k=m_{j,b}\). The omitted external shift Taylor remainder is \(O(a^{m_{j,b}-k+1})\) in the buffered norm, including its differentiated test factors. The product tends to zero at the announced rate. The center sum costs no additional power.

These estimates yield actual free buffered half-transfer convergence after the stated contact subtraction, not just convergence of the vacuum entry. For identification across \(N\), in each fixed momentum pair of the free Fock space choose the local row's single creation direction as the first orthonormal basis vector within that energy-degenerate block. Its norm is fixed by the original uniform pair weight; no \(N\)-dependent eigenvector phase is being compared. Fixed nonzero momentum pairs and the zero block embed coherently; exceptional Nyquist representatives escape to the summable tail. Embed each finite Fock space isometrically in this common Fock space (omitted modes in the vacuum). On finitely many mode blocks the cut-off time phases, finite coefficient products, shifted sources and Riemann sums converge. The background heat kernels themselves converge in Hilbert–Schmidt norm: on finite occupation patterns the eigenvalues converge, and the squared tail beyond any finite set of momenta is bounded uniformly by a constant times \(\sum_{\|n\|_\infty>R} e^{-2Lc\|n\|_\infty}\), by the free Fock product. On each fixed finite external-mode monomial the same heat convergence applies. The uniform internal and external summable bounds then show convergence in full buffered Hilbert–Schmidt norm \(\|\cdot\|_2\) by truncation and removal of the tails. Normalize by the original \(Z_N^{1/2}\), whose limit is positive by the same argument. Reflected Gram matrices for any finite collection of these subtracted ordered two-insertion histories therefore converge and stay positive semidefinite as Hilbert–Schmidt Gram matrices. This is a contact extension of these histories; it is not positivity of the raw unrenormalized collision, nor a Ward-compatible interacting extension.

Maximal Taylor orders for the channels \(j=1,2,3\) are \(4,7,10\), respectively. The vacuum has \(j=3,b=2\): the older \(d^{10}\) logarithmic obstruction makes the last order sharp for this time-only local spatial test. No necessity claim is made for all lower partial channels, since their original spin/CAR combinations may cancel. Two choices of \(\rho\) disagree only by finite contact jets, as their difference vanishes near zero and all moments are then heat-summable. Neither a new canonical score nor an interacting OS result is claimed.

## Replay

The companion passed 12,815 exact rational checks. It checks Wick channel signs on an exact three-color CAR Fock toy model with one mode per color, the derivative polynomial, original discrete moment extraction, finite-step jet equality, and the exponent inequalities. It does not use synthetic values to assert physical interacting contact terms. The physical dispersion and normalization are those of the previously verified fixed free Wilson history.
