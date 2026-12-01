# A compact weak-coupling test of the singlet pole difference

**Independent review by OpenAI Codex.** Fix spatial period $N$ divisible by four, temporal period $M\ge8$, bare mass $m=0$, periodic gauge links and spatial spin, and antiperiodic temporal Majorana spin. Take $k=(\pi/2,0,0)$. At a single time use the closed gauge-invariant two-clover operator $O_k$ of the [singlet pole calculation](ghost_poles_review.md), with the specified finite spatial paths $U_{xy}$ and normalization $g^{-2}$. Its variation uses the original spinor link rule, with a fixed nonzero polarization $\xi$ constant on each support and with its original antiperiodic continuation. Let $C_b(t)$ be its centered two-point correlation and $C_f(t)$ the canonically reflected positive two-point correlation of $Q_\xi O_k$. Centering with a fixed scalar instead of the thermal one adds a constant to the even correlation. There is no one-point subtraction in the odd correlation.

## Compact residue for these sources

The [Wilson–Majorana rectangular residue (11)](thermal_purity.md) normalizes by the complete compact Haar/Berezin partition at fixed periods. Near each of its sixteen central flat orbits one can choose a representative with central link twists at seams. Every spatial transport in the conjugation $U_{xy} F_{12}(y)U_{xy}^{-1}$ then tends to the identity **in the adjoint representation**, also for paths crossing a seam. The complete vacuum Pfaffian tends to its positive thermal free value; the unnormalized two-gluino minor tends to this same Pfaffian times the free thermal covariance. There is no zero mode at the central orbit with antiperiodic time for the Wilson matrix at zero mass.

On the logarithmic annulus with longitudinal radius $r=g^u$, $0<u<1/2$, transverse nonconstant gauge coordinates of size $g$ and perpendicular constant coordinates of size $g/r$, the [clover residue calculation](../wilson_compact_ward_root/README.md) gives, at fixed scaled variables,
$$
 F_{12}(x)/g\ \longrightarrow\
 (\text{linearized four-leaf curl at }x)+
 (\text{spacetime-constant color matrix}).
$$
The second term is generally nonzero. After replacing each adjoint path by its limit, the two independent spatial Fourier sums in the bilocal select $k$ and $-k$, so every term in an individual $O_k$ containing that constant matrix vanishes. The remaining field is linear in the nonconstant transverse Gaussian at each end. This cancellation precedes Gaussian or cone-angle averaging and therefore works in the four-clover correlation.

For $Q_\xi O_k$, variation of $F_{12}/g$ reduces at the central orbit to its ordinary linearized curl of the nearest-endpoint gluino row, giving $i\sin k_1\,\lambda(k)^TC\gamma_2\xi$. The unchanged other clover still has nonzero Fourier momentum. Insertions from differentiating a spatial path instead contain $g$ times two bounded-rescaled clovers and one gluino row, so they vanish pointwise on the scaled annulus. This uses fixed $N,M$ and fixed paths; their lengths are finite there. Consequently the surviving odd operator is exactly the gluon–gluino Fourier singlet of the earlier calculation. The old and a modified transformation that changes only $Q\lambda$ act identically on this bosonic source.

For domination, at fixed periods the norm of each clover is bounded by $C\sqrt{S_W}$ and all path multiplications are unitary. The absolute four-clover integrand, after extracting its bounded vacuum Pfaffian, is at most $C S_W^2/g^4$. Each varied operator has coefficient at most $C(\sqrt{S_W}/g+S_W/g)$ times finitely many gluino rows: the derivative of an unscaled compact clover costs $O(g)$ per inserted gluino, and the derivative of its closing path leaves both old clovers. Since $S_W$ is bounded on the finite compact lattice, the odd product is bounded by $C S_W/g^2$ times a maximum of finitely many bounded *unnormalized* two-gluino minors. Constants can depend on these periods and paths. In each numerator, $x^d e^{-x}\le C_d e^{-x/2}$ for $x=S_W/g^2$, $d=1,2$. The regular flat patches and the central cores thus cost at most $C g^{9N^3M-3}$, one logarithm smaller than the denominator. The same dominated cone Gaussian moments on compact subintervals of $0<u<1/2$ allow exhaustion to the endpoints; the bound with the doubled quadratic scale changes the cone widths by fixed factors only. All central contributions have the same open-index thermal rows after the gauge-invariant contractions. This proves convergence of the full normalized compact correlations to the indicated free thermal Wick values. No fixed-background inverse is needed away from the central limiting orbit.

## Thermal images, contact and the exact polynomial

At this $k$, $\cosh E_g=2$, $\cosh E_f=3/2$, and $b_W=1+q/2=2$. At $0<t<M$, the transverse free covariance is
$$
 G(t)=\frac{e^{-tE_g}+e^{-(M-t)E_g}}
              {2\sinh E_g(1-e^{-ME_g})}.
$$
For the centered even source the surviving crossed contraction is $3\sin^4 k_1\,G(t)^2$, strictly positive; a different fixed scalar centering adds a nonnegative disconnected constant. There is only one crossed momentum matching because $k\ne-k$ modulo $2\pi$.

For the spinor with its reflected adjoint, in the row convention of the pole calculation let
$$
 H_{\pm}=(b_W-\cosh E_f)\gamma_0
            -i\gamma_1\gamma_0\sin(\pm k_1).
$$
The separated positive and rear images combine in the Hermitian matrix
$$
 \frac{(I\sinh E_f+H_\pm)e^{-tE_f}
             +(I\sinh E_f-H_\pm)e^{-(M-t)E_f}}
             {2b_W\sinh E_f(1+e^{-ME_f})}.
$$
The negative-time propagator has opposite sign on its $\gamma_0\sinh E_f$ term; the antiperiodic image sign is minus and the spin reversal gives the stated positive expression. Both coefficient matrices are nonnegative because $H_\pm^2=I\sinh^2 E_f$. Summing $\pm k$ eliminates the momentum-odd term in each image. The resulting matrices are positive definite since $|b_W-\cosh E_f|<\sinh E_f$ for $\sin k_1\ne0$. Fixed Majorana spin identifications may conjugate these expressions by the same unitary. Multiplying $G(t)$ by the sum of the two spinor rows paired against $C\gamma_2\xi$, and by $3\sin^4 k_1$, therefore gives a strictly positive odd Wick correlation for every nonzero polarization. Pair the operator with its reflected adjoint; an arbitrary unreflected spin trace would not have this positivity property.

For $(D f)(t)=f(t+1)+f(t-1)-2f(t)$, $e^{\alpha t}$ has eigenvalue $2\cosh\alpha-2$. On the even correlation the only such values are $0$ and $12$, from zero and twice the gluon energy. On the odd correlation they are
$$
 2\cosh(E_g\pm E_f)-2=4\pm\sqrt{15}.
$$
Indeed $\sinh E_g=\sqrt3$ and $\sinh E_f=\sqrt5/2$. The cubic polynomial
$$
 h(y)=\frac{y(12-y)(33-4y)}{49},\qquad
 h(y)-1=\frac{(4y-49)(y^2-8y+1)}{49}
$$
vanishes on the two even eigenvalues and equals one on the two odd eigenvalues. A degree-three polynomial of $D$ uses separations $t-3$ through $t+3$. Thus $4\le t\le M-4$ keeps every evaluation strictly inside one temporal period, avoiding both the local spinor contact and the antiperiodic seam extension. For $M=8$ the one allowed center is $t=4$. Only spatial links and same-slice contracted rows enter the two individual sources, and their time supports are disjoint at every one of these seven separations.

The compact fixed-period limits consequently satisfy
$$
 \lim_{g\downarrow0}\frac{(h(D)C_b)(t)}{C_b(t)}=0,\qquad
 \lim_{g\downarrow0}\frac{(h(D)C_f)(t)}{C_f(t)}=1 .
$$
The convergence involves finitely many separations. The nonzero free denominators and finite dimension of the spinor row allow one sufficiently small positive coupling interval for all these $t$ and unit polarizations at fixed $N,M$ and fixed paths: converge the finitely many spinor coefficient matrices entrywise, then use the strictly positive minimum eigenvalue. For example the two response ratios differ by more than $1/2$ throughout a sufficiently small such interval. The result distinguishes the two normalized observables in the interacting finite compact *thermal* integral. It neither locates an exact interacting energy eigenvalue nor gives a coupling interval uniform under refinement, a nonperturbative critical mass, or supersymmetry of the thermal boundary condition.

## Quantitative remainder at fixed periods

**Independent check by OpenAI Codex.** The errors in each normalized correlation and in the ratios (60) are bounded by $C_{N,M}/\log(1/g)$ for the fixed paths. The argument applies also at each fixed allowed axial $0<k_1<\pi$ in (59). Uniformity in the odd row means that its polarization has norm one.

Take the [rooted product chart](../wilson_thermal_mass_root/README.md#2-pure-wilson-normalization-and-the-regular-flat-integral) around a central orbit, fixing central seam signs. Use $A_\mu=r\alpha_\mu n+(g/r)v_\mu$ for the constant rows in the Wilson generators. The longest row, of length $r$, has axis $n$, $\alpha_\mu=1$ and $v_\mu=0$. The other three $v_\mu$ belong to the real color plane perpendicular to $n$. The mean-zero transverse row is $Y=g y$ in dimension $d=9(N^3M-1)$. On $\sqrt{g}\le r\le\delta$ the polar and longitudinal Jacobians $r^2dr$ and $r^3$ and perpendicular Jacobian $(g/r)^6$ multiply the mean-zero Jacobian $g^d$ to give exactly $g^{d+6}dr/r$. The remaining rooted Haar Jacobian is smooth with its central value as in (11).

In this chart the fundamental commutator at $Y=0$ satisfies
$$
 \|e^Ae^Be^{-A}e^{-B}-I-[A,B]\|_{\rm HS}
 \le C r\|[A,B]\|_{\rm HS}.
$$
Indeed $[e^A,e^B]$ is the double integral over $[0,1]^2$ of $e^{sA}e^{uB}[A,B]e^{(1-u)B}e^{(1-s)A}$, obtained by twice integrating the differentiated exponential conjugation. Multiplication on the right by $e^{-A}e^{-B}$ gives the group commutator minus $I$. Every multiplying unitary in this integral differs from $I$ in operator norm by at most $Cr$. This estimate retains $[A,B]$ as a factor, including on every commuting background. The part of $[A_\mu,A_\nu]/g$ which is quadratic in $v$ is exactly $(g/r^2)[v_\mu,v_\nu]$. The other part is linear in $v$ with uniformly bounded coefficients. For a nonconstant plaquette, the derivative in $Y$ at $A=0$ gives its lattice curl. The difference of that derivative at $A$ is bounded by $Cr$. The Taylor remainder after division by $g$ is at most $C g\|y\|^2$. Thus every plaquette divided after subtracting the identity by $g$ differs from its summed constant linear commutator and lattice curl by at most
$$
 C(r+g/r^2+g)(1+|v|+\|y\|)^2.
$$
For inverse or translated clover leaves the same bounds follow from smooth multiplication and inversion. The actual chart enforces $|A_\mu|\le r$, including each perpendicular row, so there is no unabsorbed factor $|v|/r$ in a path, Pfaffian, minor, or differentiated clover coefficient. Each smooth unscaled coefficient differs from the central value by at most $C(r+g\|y\|)$. A differentiated path multiplying two scaled clovers has an additional factor $g$. Finite products of those factors inherit the displayed error with a fixed polynomial in $|v|+\|y\|$.

The exact Wilson plaquette normalization is $\|I-U_p\|_{\rm HS}^2=4(1-\operatorname{tr}_{\mathbf2}U_p/2)$. The scaled exact action $S_W/g^2$ therefore differs from the squared-norm sum of the leading rows by at most the same radial error factor times a polynomial. The exact action dominates $c(|v|^2+\|y\|^2)$ by the rooted-chart bound. In the leading action the sum of the mean-zero curls is zero over each plane of lattice plaquettes, so the mixed term with the constant curvature is zero. The longest row controls $|v|^2$ by the three pairs involving that row, and the positive transverse Hessian gap controls $\|y\|^2$. For the two scaled actions $s,s'$ the bound $|e^{-s}-e^{-s'}|\le |s-s'|e^{-\min(s,s')}$ retains an integrable Gaussian on the true domain. This argument applies entrywise to the odd spin matrix.

With $\epsilon=g/r^2$, the true range for each of the three longitudinal variables is $|\alpha_\mu|\le\sqrt{1-\epsilon^2|v_\mu|^2}$ when $\epsilon |v_\mu|\le1$, and is empty otherwise. For fixed $v$, relative to the three full intervals, the missing fraction is at most the sum of the three $\epsilon^2|v_\mu|^2$, by $1-\sqrt{(1-x)_+}\le x$ for $x\ge0$. The Gaussian lower bound on the leading action holds throughout the full intervals, so the missing integral, including any polynomial weight, costs at most $C\epsilon^2$. Choose the physical central chart as a product of the two small constant and mean-zero neighborhoods. The complementary leading Gaussian tail in $y$ is bounded by $C e^{-c/g^2}$. Since
$$
 \int_{\sqrt g}^{\delta}\frac{dr}{r}(r+g/r^2+g+(g/r^2)^2)
 \le \delta+\frac12+g\log(\delta/\sqrt g)+\frac14,
$$
each raw error in the annulus is bounded by $C g^{d+6}$. The central core, compact regular flat charts and complement satisfy the same bound by the weakened-action estimates above. The leading radial integral contributes $\tfrac12\log(1/g)+\log\delta$, and the additive term costs at most $Cg^{d+6}$ as well. The rectangular vacuum residue is positive. Dividing each raw integral by the full vacuum integral, then subtracting the square of the normalized one-point function and forming (60), gives the asserted bound. At fixed periods the finite list of strictly positive leading odd spin matrices has a positive common least eigenvalue after fixing $k$ and the paths.

## Positive thermal transition energies

Let $M\ge10$ and $5\le t\le M-5$. For either source let $A$ be its physical time-zero operator, centered at its actual thermal mean in the even case. Write $e^{-E_i}$ for the nonzero eigenvalues of the one-step physical transfer, counting multiplicity and using dimensionless $E_i$. Put $A_{ij}=\langle i|A|j\rangle$ in its eigenbasis. The positive weights
$$
 \frac{e^{-(M-t)E_i-tE_j}|A_{ij}|^2}
 {\displaystyle\sum_{\substack{i',j'\\\mathrm{transfer\ states}}}
        e^{-(M-t)E_{i'}-tE_{j'}}|A_{i'j'}|^2}
$$
define a probability law on pairs of transfer states. Vectors in the kernel of the transfer have no weight at any sampled interior time. The normalization is the ordinary thermal trace times its normalized correlation. For $y=2[\cosh(E_i-E_j)-1]$ the expectation of each polynomial of degree at most four equals the corresponding polynomial of $D$ applied to the thermal correlation, divided by the correlation. This follows termwise from the finite shift formula on the nine interior times; all polynomial moments in that formula are finite by those separated trace bounds.

Let $a<b$ be the two roots for this source in (59). At $k_1=\pi/2$ they are $0,12$ for the even row and $4-\sqrt{15},4+\sqrt{15}$ for the odd row. Applying the fixed-period error bound at the nine times to the nonnegative quartic gives, uniformly in unit odd polarization,
$$
 0\le\mathbb E_g[(y-a)^2(y-b)^2]\le\frac{C_{N,M}}{\log(1/g)},\qquad
 \Pr_g\{\operatorname{dist}(y,\{a,b\})\ge\delta\}
 \le\frac{4C_{N,M}}{(b-a)^2\delta^2\log(1/g)} .
$$
The maximum of the two distances is at least $(b-a)/2$. The two limiting masses are also identified with a bounded logarithmic error. With $z=(y-a)/(b-a)$, the polynomial $1-3z^2+2z^3$ takes values one and zero at $a,b$ and has zero derivative at both. Its difference from the indicator of $y\le (a+b)/2$, divided by $(y-a)^2(y-b)^2$, is bounded on $[0,\infty)$ by the double vanishing at both roots and its decay at infinity. The cubic moment thus gives the probability of this lower interval within $C_{N,M}/\log(1/g)$ of its free mass. In terms of the free correlation $c(t)$, that mass equals $[b-(Dc)(t)/c(t)]/(b-a)$, by evaluating the mean of a two-point law, and the upper mass is its complement. The measured energies are transition differences in the thermal trace, weighted by the specified source.

## A conserved-charge obstruction in the compact interacting transfer

At $4\mid N$, $k_1=\pi/2$, $M\ge10$ and $5\le t\le M-5$, write $A$ for the even spatial source above and $B$ for its original odd link variation on the physical transfer Hilbert space, in the same time-zero representation. Let $T$ be the physical transfer and set $H=-\log(T/\|T\|)$ on its positive spectral space. Its finite-dimensional eigenspaces have dimensionless energies $E_i\ge0$, where here $i$ labels *distinct* energies. Denote the projections by $P_i$. Consider any possibly coupling-dependent implementer $Q$ which preserves the energy subspaces and implements the specified field variation on their matrix elements:
$$
 B_{ij}=Q_i A_{ij}-A_{ij}Q_j,\qquad
 A_{ij}=P_i A P_j,\quad B_{ij}=P_i B P_j,\quad Q_i=P_i Q P_i .
$$
These finite-matrix identities also define the required weak sense of the commutator for an unbounded charge. Suppose $\|Q_i\|^2\le K_g(1+E_i)$ on every block. Any constant charge phase in the implementation leaves the squared bounds unchanged. Then
$$
 \|B_{ij}\|_{\rm HS}^2
 \le2 K_g(2+E_i+E_j)\|A_{ij}\|_{\rm HS}^2
 \le4K_g e^{E_i+E_j}\|A_{ij}\|_{\rm HS}^2 .
$$

Use the polynomial $p(y)=y(y-12)^2$, nonnegative for every physical transition variable $y=2[\cosh(E_i-E_j)-1]$. The positive $M$-slice spectral trace for $B$ has unnormalized weights $\|T\|^M e^{-(M-t)E_i-tE_j}\|B_{ij}\|_{\rm HS}^2$. Multiplying the inequality by its common positive scalar weight and by $p(y)$ yields the exact bound
$$
 0\le (p(D)C_{\rm odd}^{M})(t)
 \le4K_g\,\|T\|^2\frac{Z(M-2)}{Z(M)}
                  (p(D)C_{\rm even}^{M-2})(t-1).
$$
Here the superscript is the time period of the correlation, $Z(M)=\operatorname{Tr}(T^M)$, and centering the even source separately at either period has the same effect in this identity: a scalar alters only the diagonal blocks where $p(0)=0$. The cubic samples only separated interior times on both rectangles. All projectors, matrix elements before recentering and energies in the two traces belong to the same spatial transfer. The argument uses the ordinary thermal trace of physical operators and places no invariance condition on the Gibbs state.

The [kinetic and Fock norm bounds](README.md) give $\|T\|\le e^{C N^3}\lambda_0^{3N^3}$, where $\lambda_0$ is the one-bond Haar integral of the temporal Wilson weight. For $\beta=4/g^2$ it satisfies $\lambda_0\le C\beta^{-3/2}$: in the radial Haar integral over $0\le\theta\le\pi$ use $\sin^2\theta\le\theta^2$ and $1-\cos\theta\ge2\theta^2/\pi^2$. By the [compact partition residue (11)](thermal_purity.md), $g^{18N^3}Z(M-2)/Z(M)$ has a finite strictly positive limit. Thus $\|T\|^2 Z(M-2)/Z(M)$ is bounded at fixed $N,M$. Rescaling the transfer by any positive scalar cancels out of this product and $H$.

In the shorter-period even correlation the free response vanishes identically at all sampled times. The quantitative remainder above gives
$$
 0\le(p(D)C_{\rm even}^{M-2})(t-1)
       \le C_{N,M}/\log(1/g).
$$
On each of the two odd rates the eigenvalue satisfies $y^2=8y-1$ and hence $p(y)=15y+16\ge76-15\sqrt{15}>0$. The free odd correlation $c_{\rm odd}^{M}(t)$ has positive residues at both reduced rates for every unit polarization. Therefore
$$
 \lim_{g\downarrow0}(p(D)C_{\rm odd}^{M})(t)
 \ge (76-15\sqrt{15})c_{\rm odd}^{M}(t)>0 .
$$
The positive lower bound can be made uniform across unit polarizations at these fixed periods. Combining the three estimates gives $K_g\ge c_{N,M}\log(1/g)$ for every such implementer at every sufficiently small positive $g$. In particular a conserved charge with the original link variation and a coupling-independent energy-block bound as above is excluded on this interacting regulator. The ordinary unbroken relation $Q^2=H$ for a self-adjoint unit-normalized charge would give $\|Q_i\|^2=E_i$. A putative anticommutator measured from a coupling-dependent energy origin requires an explicit bound on that shift before drawing the same conclusion. The proof fixes the lattice box and the original link variation.

**Lower bound for an approximate implementation in the unfiltered thermal norm.** For an operator $X$, write $\|X\|_{M,t}^2$ for its physical thermal two-point pairing at the indicated separation. Write $\|X\|_{M,t;I}^2$ for the same positive sum over energy blocks restricted to $y\in I=[1/16,8]$. Both odd free roots lie in $I$. Since $p(y)\ge(1/16)4^2=1$ on $I$, the preceding energy-block inequality gives, for any strongly conserved $Q$ with $\|Q_i\|^2\le K(1+E_i)$,
$$
 \|[Q,A]\|_{M,t;I}^2\le 4 K\|T\|^2\frac{Z(M-2)}{Z(M)}
               (p(D)C_{\rm even}^{M-2})(t-1)
     \le \frac{C_{N,M}K}{\log(1/g)} .
$$
Here the commutator may be defined first as a form on finite energy sums; the same block estimate with polynomial one gives a finite thermal norm by the unfiltered shortened correlation. For $0\le y<1/16$ one has $y^2-8y+1\ge129/256$, and for $y>8$ it is at least one. The unnormalized odd fourth-degree test therefore gives
$$
 \|B\|_{M,t;I}^2\ge\|B\|_{M,t}^2
       -\left(\frac{256}{129}\right)^2
       \left(\big[D^2-8D+1\big]^2 C_{\rm odd}^M\right)(t)
 \ge\|B\|_{M,t}^2-\frac{C_{N,M}}{\log(1/g)} .
$$
Restricting the norm of the discrepancy to $I$ and using its triangle inequality yields
$$
 \frac{\|B-[Q,A]\|_{M,t}}{\|B\|_{M,t}}
 \ge \sqrt{1-\frac{C_{N,M}}{\log(1/g)}}
       -\sqrt{\frac{C_{N,M}K}{\log(1/g)}} .
$$
The denominator is uniformly bounded below at small coupling for every unit polarization by its positive free limit. Consequently for each fixed $K\ge0$ the infimum of this relative discrepancy over all conserved $Q$ with the stated energy bound tends to one. The zero operator is allowed in this comparison class and realizes the matching upper bound. This is an assertion about the specified gauge-invariant probe and its original odd variation.

## Midpoint transport with variable gluino mass

Take even $M=N\ge10$, time $t=N/2$, and a fixed positive axial Fourier label $j<N/2$. Write $k_1=2\pi j/N$, $q=4\sin^2(k_1/2)$ and $b=1+m+q/2$ for the Wilson row at $|m|\le1/2592$. Let $E_b,E_f$ denote the positive dimensionless gauge and gluino pole energies. The nonzero spatial sine implies $E_f>0$ because
$$
 \cosh E_b=1+q/2,\qquad
 2b(\cosh E_f-1)=(b-1)^2+\sin^2k_1,\qquad
 2b(\cosh E_f-\cosh E_b)=m^2-q^2/2 .
$$
The last identity follows by substituting $\sin^2 k_1=q-q^2/4$. The central thermal Pfaffian in (11) is positive throughout this mass interval: $b$ for each spatial mode is positive and every factor $1+e^{-NE_f}$ is positive, with the zero-energy case allowed for the spatial zero mode. Equivalently the even, antiperiodic temporal grid has no real Wilson zero. All unnormalized two-row minors are smooth on the compact link domain. The fixed-period chart estimate therefore applies to the massive probe as well. Both summed spin-reflection residue matrices remain positive definite since $\sinh^2 E_f=(b-\cosh E_f)^2+\sin^2k_1$.

At the midpoint the two signs of the gauge rate have equal weights. Conditioning on the sign of the gluino rate therefore gives weights $1/2$ for $|E_f-E_b|$ and $E_b+E_f$ for every unit polarization. The same equal weighting at both scalar contractions gives $0,2E_b$. Within each law the two absolute frequencies are distinct since $E_b,E_f>0$. This includes $|m|=q/\sqrt2$, where the two *laws* coincide. The compact nine-time argument passes these laws to their weak-coupling limits using the two values of $2(\cosh(E_b\pm E_f)-1)$ for the odd quartic. Its bounded fourth $y$-moment ensures uniform integrability of the absolute physical frequency $N\operatorname{arcosh}(1+y/2)$ at each fixed $N,m$. With $W_1$ denoting minimum expected absolute frequency difference over couplings of the even and odd laws, one-dimensional increasing matching of the two ordered pairs of atoms gives
$$
 \lim_{g\downarrow0}W_1=N|E_f-E_b|.
$$
Both matched distances on the physical axis equal the displayed value, including when the lower odd atom exceeds the upper even atom.

For a mass sequence with $Nm_N\to z$ set $p=2\pi j$. Then $N^2q\to p^2$, $b\to1$, $N^2(b-1)^2\to z^2$ and $N^2\sin^2 k_1\to p^2$. The exact identity $\cosh E-1=2\sinh^2(E/2)$ gives $NE_b\to p$, $NE_f\to\sqrt{p^2+z^2}$. Hence the ordered distance tends to $\sqrt{p^2+z^2}-p$.

If $N^2m_N\to\mu$, both $NE_b$ and $NE_f$ tend to $p$. By the mean-value theorem there is a $\theta_N$ between them in dimensionless energy (take their common value at coincidence) with $N\sinh\theta_N\to p$. Therefore
$$
 N^3|E_f-E_b|
 =\frac{|N^4(m_N^2-q^2/2)|}{2bN\sinh\theta_N}
 \longrightarrow\frac{|\mu^2-p^4/2|}{2p}.
$$
For the two labels $j,2j$, minimize the maximum of their weak-coupling-first physical distances over the same mass in the stipulated interval. Each finite-$N$ objective is continuous. A near-minimizing sequence with vanishing error on the $N^2$-rescaled objective is bounded on that scale, using $m=0$ as a competitor. In particular $|E_{f,j}-E_{b,j}|\le C/N^3$, hence $E_{f,j},E_{b,j}\le C/N$. The exact dispersion identity and the mean-value theorem give
$$
 |m_N^2-q_j^2/2|\le C/N^4,\qquad |N^2 m_N|\le C .
$$
Every subsequential lower limit thus admits a further subsequence with $N^2m_N\to\mu$. Putting $x=\mu^2/p^4$, the preceding single-mode formula bounds that lower limit by the following minimum from below:
$$
 p^3\min_{x\ge0}\max\left(\frac{|x-1/2|}{2},\frac{|x-8|}{4}\right)
 =\frac{5p^3}{4}.
$$
Indeed $15/2\le |x-1/2|+|x-8|$ gives the lower bound and $x=3$ attains it. This minimizer in $x$ is unique. The sequence $m_N=\sqrt3 p^2/N^2$ is eventually admissible and attains the matching upper limit.

For every sufficiently large even $N$ one can further identify the unique optimizing mass. On each nonmatched mode at given $|m|>0$, the positive mass gives a strictly smaller absolute energy difference than the negative mass: the sign of $\cosh E_f-\cosh E_b$ is fixed by $m^2-q^2/2$ and its magnitude is strictly smaller at the larger $b$. On the nonnegative interval $E_f$ is strictly increasing, since $2b^2\partial_m\cosh E_f=b^2-1-\sin^2 k_1$ is already $q^2/2>0$ at zero. The two matching masses $q_j/\sqrt2<q_{2j}/\sqrt2$ eventually both lie in the allowed interval. Before the first matching mass both mismatches decrease, and after the last both increase. Between them the first increases strictly from zero and the second decreases strictly to zero. Thus the unique minimizer lies strictly between and solves
$$
 E_{f,j}(m_N)+E_{f,2j}(m_N)=E_{b,j}+E_{b,2j},
 \qquad \lim_{N\to\infty}N^2m_N=\sqrt3 p^2.
$$
The positive sign here concerns the exact finite-box minimizer. Asymptotically minimizing sequences can have either sign.
