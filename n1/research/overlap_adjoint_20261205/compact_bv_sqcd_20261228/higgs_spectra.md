# Gauge-invariant spectra and a full chiral multiplet

Which physical measurement detects the tail in [Light vectors](light_vectors.md)? We give explicit positive spectral densities for local gauge singlets including a supermultiplet. There is a continuum down to zero invariant mass in these channels, even though they use **only massive particles in each regular fiber**. The comparison includes a spinor term in the top component which affects the entire massive spectrum.

Use [Higgs fields](higgs_fields.md), [Higgs charges](higgs_charges.md), and the same spin, time reflection and Wick convention. Work first at fixed regular $q$ and in any real orthogonal frame diagonalizing $M(q)$. Then take the classical families with $n>3d$, $a=\ell\rho$, $q=Z/\ell$ for the averaging and power laws. The formulas concern the positive-energy spectrum and separated Schwinger functions. Arbitrary Euclidean contact subtractions are irrelevant to those two statements.

## 1. Singlets and charges

Put $B=(F_{23},F_{31},F_{12})$, $E=(F_{14},F_{24},F_{34})$ with color indices suppressed. Use the local fields
$$
 \begin{aligned}
    L&=\sum_a :\chi_1^a\chi_2^a: ,&
    V&=\sum_a :B_a^2+E_a^2: ,\\
    P&=2\sum_a :B_a\cdot E_a: ,&
    A&=\sum_a :D_a^2: .
 \end{aligned}                                                      \tag{1}
$$
The first two spinor components have positive chirality in the packet basis. The reflected adjoint of $L$ uses the reversed order and $S=C\gamma_4$. $P$ is reflection odd, so one may use $iP$ for a self-adjoint pseudoscalar. All two-point spectral densities below are for the **reflected norm**, including for $P$. The $B$ here is the magnetic field, unrelated to the scaled Proca potential in Fields (5). Wick contractions are subtracted at the shared $q$. Thus (1) kills the vacuum projection in every fiber when acting on its vacuum. Unconditional subtraction of just one constant need not have this property.

Let $Q_1,Q_2$ be the upper two rows of Charges (10). Write the action on fields as the graded commutator and on vacuum states by the same symbol. Then $Q_i^\dagger L=0$ in this action. Indeed the lower two rows of the variation of $\chi_+$ vanish by Charges (2). Define
$$
  \begin{split}
    \Xi_{a i}&=\sqrt2\sum_b Y_{ab}\xi_{b i},\qquad i=1,2,\\
    J&=2\sum_a :\Xi_{a1}\chi^a_2+\chi^a_1\Xi_{a2}: ,\\
    L_{\rm top}&=Q_1 Q_2 L=-V+P+A+J .                              \tag{2}
  \end{split}
$$
Here $Y_{ab}=(q^\dagger i t_a)_b$ as in Fields (4). In particular the expression uses no division by a mass. It is a gauge singlet and polynomial including $q$. Use the same root prescriptions on the lattice as for other Wick labels in Fields. Formula (2) is on physical states and separated insertions. At coincident sources the spin equation in its derivation must be represented by its [equation contacts](wick_ward.md).

For a verification in the packet matrices, the upper block of $Q_\alpha\chi_i=U_{i\alpha}$ is
$$
              U=i\sum_j \sigma_j^{\rm Pauli}(B_j-E_j)-iD\,1 .
$$
At each color the boson part of $Q_1 Q_2(\chi_1\chi_2)$ is $-\det U$. The remaining terms are $(Q_1 U_{12})\chi_2+\chi_1(Q_1 U_{22})$. The curvature variation $\gamma(d\ell)$ in column two has upper entries $-2(\slashed\partial\chi)_1,-(\slashed\partial\chi)_2$ for ghost $e_1$, by multiplying the four $\gamma$ matrices. The second entry also receives $-i Q_1 D=\Xi_2$ from the two real scalar slots in Charges (2). On the linear free equations $(\slashed\partial\chi)_i=-\Xi_i$ for $i=1,2$. This gives (2). Equivalently the two upper entries before using the equations are $2\Xi_1-2\mathcal E_1,2\Xi_2-\mathcal E_2$, where $\mathcal E_i=(\slashed\partial\chi)_i+\Xi_i$. Global charges act on the Wick tensors by the graded sum since the vacuum and its two-point contraction are invariant. One can first apply this calculation to point splits on the finite tensor core and use the smeared Wick limits. In the positive-energy description a compact spacetime smear gives rapid decay in total energy, which dominates every separate energy, and the finite-particle multipliers of the charges have polynomial energy growth. This proves the domain assertion also for the local products.

## 2. A spectral table at a fixed mass

Use $u$ for invariant mass **squared** of the produced state. For a scalar label $O$ the convention outside coincidence at Euclidean radius $r>0$ along time is
$$
   \langle O^\dagger O\rangle(r)
     =\int_0^\infty \rho_O(u)\,G_{\sqrt u}(r)\,du,\qquad
           G_m(r)=\frac{m K_1(mr)}{4\pi^2 r}.                      \tag{3}
$$
The adjoint at reflection means the OS pairing. Set $x=m^2$ for one eigenvalue of $M(q)$, $h=u/2-x$, and
$$
                d_2(u,x)=\frac{\mathbf1_{u>4x}}{16\pi^2}
                                  \sqrt{1-4x/u}
$$
where this is zero below threshold. The contribution from **one** such color is $d_2(u,x)W_O(u,x)$ in the following table.

| Label $O$ | $W_O(u,x)$ | Degree $l$ in $u,x$ |
|---|---|---:|
| $L$ | $h$ | 1 |
| $V$ | $2(2h^2+x^2)$ | 2 |
| $P$ | $4(h^2-x^2)$ | 2 |
| $A$ | $2x^2$ | 2 |
| $J$ | $8xh$ | 2 |
| $-V+P+A$ | $8h^2$ | 2 |
| $L_{\rm top}$ | $4uh$ | 2 |

The two middle spinor descendants $Q_i L$ have spectral Gram at four-momentum $p$ equal to the scalar weight for $L$ times $2(p^0 1+\sum_b\sigma^b p_b)_{ji}$ in the $(i,j)$ Gram entry. Here $\sigma$ is the matrix triple of Charges (10). This follows by moving $Q_i^\dagger$ through $Q_j$ to the annihilated state. For $Q_1Q_2$ the same operation twice gives the determinant $4u$. These identities hold fiberwise and after mixing. In particular the omitted contribution from replacing the top by just its bosons would be $8xh$, a fraction $2x/u$ at positive phase space.

To prove the scalar table, take future on-shell $p,k$ of mass $m$, so $p\cdot k=h$ for signature $(+---)$ and total square $u$. Convolving the two positive scalar measures $d^3p/((2\pi)^3 2p^0)$ and $d^3k/((2\pi)^3 2k^0)$ gives $d_2(u,x)$ times the scalar spectral measure. Indeed in the total rest frame the spatial delta sets $\mathbf k=-\mathbf p$ and the energy delta sets $|\mathbf p|^2=u/4-x$. With $(2\pi)^4\delta^4$ the integral is $\sqrt{1-4x/u}/(8\pi)$, and passing to $du$ in (3) divides this by $2\pi$. This derivation is on the forward cone. It does not make sense of the unsubtracted Euclidean loop at the origin.

* By Fields (4) the same-species, same-chirality propagator of $\chi$ vanishes. The off-diagonal mass matrix pairs $\chi$ only with the matter image. The reflected upper two-component Gram numerator for $\chi$ is the Weyl matrix of $p$ with determinant $p^2=x$ and value $p^0 1$ on the time axis. This follows directly by restricting the reflected kernel in Charges (9), or averaging the two singular spin columns with cancellation of the diagonal mass term. Exterior pairing for $\chi_1\chi_2$ gives the symmetric polarization of this determinant at $p,k$, namely $p\cdot k=h$. This fixes the normalization in (1) without a Majorana loop convention.
* The field $\Xi$ has the same reflected two-component kernel multiplied by $x$, since $2 YY^\dagger=M$. The reflected pairing between $\Xi$ and $\chi$ of these chiralities is zero. In (2) one uses the antisymmetric spin contraction between different species, of norm twice the determinant polarization for a single species. The factor $2$ outside and the additional $x$ therefore give $8xh$. No massless tangent matter is involved.
* $D=m s$ in Fields (5) gives the entry for $A$ including the two Wick pairings. The curvature is the curl of a unit-normalized Proca potential, since $dB_{\rm Proca}=mF$ for the scaled field there. On two polarization vectors the scalar contraction for $V$ has tensor $h\eta_{\alpha\beta}-k_\alpha p_\beta$ up to an overall sign. Both longitudinal terms in the polarization sums drop by transversality. The contraction of this tensor with itself is $2h^2+x^2$. For the dual contraction in $P$ the tensor is the volume tensor contracted with $p,k$, up to the Wick rotation phase. Its polarization square is $2(h^2-x^2)$, seen in the pair rest frame from the two transverse entries of magnitude $2p^0|\mathbf p|$. Include the two Wick pairings for each. The tensor and dual tensor have zero cross-contraction. The scalar, vector and spin two-particle channels used in the last two rows are orthogonal.
* Thus the sum of the boson entries is $8h^2$ and the full sum is $8h(h+x)=4uh$. This derives the charge identity a second way, including the scalar and matter pieces. Equation (2) and the charge argument sample the **same** invariant labels as in the table.

Here is an independent position-space check. Write $b_m=-2G'_m(r)/r$ and $a_m=x G_m(r)$. Along the time axis a magnetic covariance is $b_m$ and the electric covariance is $-(a_m+b_m)$ using the free equation off zero. A single color gives
$$
 \begin{array}{c|c}
       L & (G'_m)^2\\
       V &6[b_m^2+(a_m+b_m)^2]\\
       P &12 b_m(a_m+b_m)\\
       A &2a_m^2\\
       J &8x(G'_m)^2 .
 \end{array}                                                       \tag{4}
$$
In particular the sum for the top component is $4(\partial_r^2+3\partial_r/r)(G'_m)^2$ at positive separation. Use $G''_m+3G'_m/r=xG_m$ and its derivative. These identities use ordinary conditional Wick pairing with the reflected sign for $P$.

## 3. Averaging and the infrared powers

The exact mixed density uses the expected counting measure of [Light vectors (5)](light_vectors.md#2-large-volume-law):
$$
 \begin{aligned}
   \rho_O(u)
      &=\int d_2(u,\lambda/\ell^2)
                      W_O(u,\lambda/\ell^2)\,d\sigma(\lambda),\\
   \rho_O(u)&\sim k_O\,u^{\alpha+l}\quad(u\downarrow0),\\
   k_O&=\frac{\alpha C_* \ell^{2\alpha}}{16\pi^2}
               \int_0^{1/4} z^{\alpha-1}\sqrt{1-4z}\,W_O(1,z)\,dz>0 .
 \end{aligned}                                                       \tag{5}
$$
Indeed the rescaled finite measures $s^{-\alpha}d\sigma(sz)$ on the compact interval $[0,1/4]$ tend weakly to $\alpha C_* z^{\alpha-1}dz$ as $s\downarrow0$, by their distribution functions. Use $s=\ell^2 u$ and the homogeneous table. In particular
$$
    k_A=\frac{\alpha C_*\ell^{2\alpha}}{8\pi^2 4^{\alpha+2}}
                                       {\rm B}(\alpha+2,3/2),
           \qquad k_{L_{\rm top}}=4k_L .
$$
All the densities are positive for every $u>0$, with no zero-energy or one-particle atom. The invariant subspace accessed by any of these scalar labels has no positive lower mass threshold. A smooth spacetime smear with nonzero integral has strictly positive spectral weight locally near the tip, since its Fourier transform is continuous and nonzero there. This diagnostic avoids the separate, already massless tangent multiplets of Fields. For a *fixed* regular orbit as in [Selecting an orbit](higgs_selection.md), the same channels have threshold $2\min_a m_a>0$ in mass. These are conclusions about the indicated vacuum sectors of the weak trajectories.

Writing $\delta=\alpha+l$, the large-distance equivalent is
$$
    \boxed{\displaystyle
     \langle O^\dagger O\rangle(r)\sim
        \frac{2^{2\delta}}{\pi^2}
          \Gamma(\delta+1)\Gamma(\delta+2)\,
                    k_O\,r^{-4-2\delta}.}                          \tag{6}
$$
In fact $\sigma([0,s])\le C s^\alpha$ for all $s>0$, so (5) is also an upper bound up to a constant for all $u>0$. In (3) change variables to $y=r\sqrt u$, use this dominator and integrate $y^{2\delta+2}K_1(y)$. For example the identity
$$
     \int_0^\infty y^{b-1}K_\nu(y)\,dy
          =2^{b-2}\Gamma((b-\nu)/2)\Gamma((b+\nu)/2)
                  \qquad(b>|\nu|,\ \nu\ \text{real})
$$
follows by inserting $K_\nu(y)=\frac12(y/2)^\nu\int_0^\infty t^{-\nu-1}e^{-t-y^2/(4t)}\,dt$ and changing order by positivity. It gives (6). Each averaged power survives smearing around the two points by fixed compact bumps of integral one by uniformity of the radial equivalent at bounded offsets for the reflected scalar correlator.

For illustration, take $SU(2)$ with $f\ge3$. All three masses coincide at a given $Z$. With $\lambda=\ell^2 m^2$ and $\alpha=4f-3$, $3\lambda^3/(16\pi^2)$ has Gamma shape $\alpha/3$ and rate one, so
$$
            C_*=\frac{3(3/(16\pi^2))^{\alpha/3}}
                              {\Gamma(1+\alpha/3)} .
$$
At $f=3$ the bottom and top powers of $1/r$ are respectively $24$ and $26$. For $SU(3)$ with five pairs, $\alpha=13$ gives $32$ and $34$. These are infrared tails of the mixed law. The ultraviolet canonical powers and finite-$g$ running of the original theory are separate issues.

## 4. A contact-independent momentum signature

There is an equivalent test at small Euclidean momentum. In a rotation-invariant prescription write $y=p_E^2>0$ for the squared momentum. Up to a polynomial of degree at most $\delta-1$, the leading nonanalytic term of the two-point function is
$$
              (-1)^\delta k_O\, y^\delta\log(1/y)
                    +o(y^\delta\log(1/y)).                          \tag{7}
$$
Here $\delta$ is an integer. A change of the fixed scale in the logarithm does not affect this statement. Indeed the subtracted Stieltjes transform is
$$
                (-y)^\delta \int_0^\infty
                       \frac{\rho_O(u)}{u^\delta(u+y)}\,du .
$$
The subtractions at zero through order $\delta-1$ have no infrared divergence. At the other end $\rho_O(u)=O(u^l)$ since the number of roots is $d$ and the weights on their support are bounded by $C u^l$. Thus the displayed integral converges at infinity. With an upper spectral cutoff the difference from (3) in momentum variables is a polynomial by division. Removing the cutoff in the subtracted expression gives a tempered extension, equal to (3) off the origin by exponential Euclidean decay at fixed positive separation. Every other local extension differs by a polynomial, whose higher orders are smaller than (7). On any small fixed interval at zero put $\rho_O(u)/u^\delta=k_O+o(1)$ to get the logarithm by comparison. Thus the exact top-to-bottom relation in momentum is a factor $-4p_E^2$ modulo local contacts. This sign comes from applying the **Euclidean Laplacian** to the bottom correlator.

In $SU(3)$ at five pairs, for instance, $k_J/k_{L_{\rm top}}=221/496$. Indeed in (5) average the table at $u=1$ against $4z\sim {\rm Beta}(\alpha,3/2)$ with $\alpha=13$ and take the ratio. This uses one common distribution of masses in all components.

The [spectral calculator](higgs_spectra.py) evaluates this table. [The replay](check_higgs_spectra.py) checks the action on the original spin blocks, polarization sums, spectral versus position integrals and the averaged low-mass coefficients.
