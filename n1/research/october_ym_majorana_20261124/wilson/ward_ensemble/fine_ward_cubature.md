# Finite Haar moment bounds for the original signed thermal Ward determinant

Take the actual fine $SU(2)$ lattice of side $N\ge 3$, volume $V=N^4$, stiffness $\beta\ge0$ and the physical clover insertions. Write $Y$ for one undivided insertion on $k=1$ field, or the undivided difference of products defining the fitting determinant or numerator on $k=2$ independent fields. The reference $dH$ is product probability Haar on all links of all replicas. A positive factor $Z_{\rm g}^{-k}$ converts the following integrals to the original normalized pure expectations. It cancels from their sign. All fermion cofactors here are complementary Pfaffians, including at singular Wilson operators. [Ward polynomials](../signed_window/critical_mass_true_ward_leading_polynomials.md) · [Thermal clovers](wilson_gauge.py)

For a positive plaquette let $x$ be the real part of its fundamental quaternion, so its Boltzmann factor is $e^{-\beta(1-x)}$. For an integer $J$ with $J+2>2\beta$, replace this single factor by the positive polynomial times its original constant,
$$
 e^{-2\beta}\sum_{\substack{0\le j\le J\\\mathrm{Taylor\ orders}}}
 \frac{[\beta(1+x)]^j}{j!}.
$$
The true factor divided by this one lies in $[1,1+\rho]$, where
$$
 \rho=
 \frac{(2\beta)^{J+1}}{(J+1)!\,[1-2\beta/(J+2)]}
 \left[\sum_{\substack{0\le j\le J\\\mathrm{Taylor\ orders}}}
 \frac{(2\beta)^j}{j!}\right]^{-1}.
$$
Indeed every omitted power divided by the Taylor polynomial is increasing for positive argument, by differentiation termwise, and the omitted tail at $2\beta$ is bounded geometrically. Let $W$ be the product of the original factors over the $6kV$ plaquettes and $W_J$ their polynomial replacement. When $6kV\rho<1$,
$$
 W_J\le W\le(1+\eta)W_J,\qquad
 \eta=\frac{6kV\rho}{1-6kV\rho}.
 \tag{1}
$$
This follows by bounding $(1+\rho)^{6kV}$ with the geometric series of ratio $6kV\rho$.

**A finite sign criterion.** In each one of its link quaternions the polynomial $Y$ has total degree at most 26. In a Majorana Pfaffian monomial, the factors varying with one link use distinct Grassmann coordinates among the 24 at its two endpoints. Thus at most twelve bilinears can vary, each of quaternion degree two. Deleting any labeled rows and columns preserves this argument. One source and one sink clover contribute at most two more powers because a plaquette uses each of its links once. The spatial sums and the temporal difference preserve the degree. In a two-field determinant each factor belongs to its own field. [One-link Grassmann degree](../signed_window/source_review.md)

On the unit quaternion sphere a sharper degree suffices. The part of the Grassmann bilinear varying with the chosen link connects its two endpoints. After constant endpoint spin basis changes its coefficient across the endpoints has two copies of the adjoint rotation and zero rows and columns, since the forward spin projector has rank two and the backward term supplies its skew transpose in the Majorana form. Coefficients of its exterior exponential are minors of this cross matrix. Each minor is a sum of products of at most two minors of the rotation. Minors of orders zero and three are one, and every order-two minor of a special orthogonal three-matrix is a signed matrix entry. Thus each varying coefficient has quaternion degree at most four on the sphere. Two clovers raise the bound for $Y$ to six on that link. The reductions are simultaneous: project each link separately onto its finite space of restricted degree-six polynomials. Each projection fixes $Y$ and those on different links commute. [Wilson spin projections and one-link degree](finite_inertia/ward_residues/patch_moments.md)

Exactly six positive plaquettes use a fine link. Thus product Haar moments through degree $6J+12$ per link integrate $W_J$, $Y W_J$ and $Y^2 W_J$ exactly. For rational real mass and stiffness the common positive exponential constant can be removed from all three. The source conventions use rational quaternion and spin-matrix coefficients or rational real and imaginary parts. For a Haar quaternion, any monomial with an odd component exponent integrates to zero. For even exponents $2r_i$, $i=0,1,2,3$ labeling the four real coordinates, the moment is
$$
 \frac{\prod_{i=0}^{3}(1/2)_{r_i}}{(2)_{r_0+r_1+r_2+r_3}},
 \qquad (a)_r=a(a+1)\cdots(a+r-1),\quad (a)_0=1 .
$$
This follows by computing the same four-dimensional Gaussian monomial in Cartesian and polar coordinates. Let $Q$ denote this finite Haar moment evaluation, retaining the common real exponential if needed. By (1) and Cauchy–Schwarz for the positive weight $W_J$,
$$
 \left|\int Y W\,dH-Q(Y W_J)\right|
 \le \eta\sqrt{Q(W_J)\,Q(Y^2 W_J)} .                                     \tag{2}
$$
Centering the multiplier interval $[1,1+\eta]$ instead gives
$$
 \left|\int Y W\,dH-(1+\eta/2)Q(YW_J)\right|\le
 (\eta/2)\sqrt{Q(W_J)Q(Y^2 W_J)} .
$$
Hence $(2+\eta)^2 Q(Y W_J)^2>\eta^2 Q(W_J)Q(Y^2 W_J)$ certifies the sign of $Q(Y W_J)$ for the original Wilson integral. For the bare pilot $N=6$, $\beta=8$ and two independent fields, $J=64$ gives degree $396$ per link and $\eta<2^{-50}$. The three full-lattice moments in (2) remain unevaluated.

A positive rule realizing all these moments can also be given explicitly. Write the quaternion as two complex coordinates of magnitudes $\sqrt t,\sqrt{1-t}$ with independent phases. Normalized Haar has $t$ uniform on $[0,1]$ and both phases uniform. For total degree $D$, take $D+1$ equally spaced points in each phase. All nonzero Fourier modes of degree at most $D$ average to zero. A surviving monomial has even degree in each complex plane, so its conditional phase mean is a polynomial of degree at most $\lfloor D/2\rfloor$ in $t$. A Gauss–Legendre rule with $2s-1\ge\lfloor D/2\rfloor$ integrates it exactly. Taking the product over links implements $Q$. The number of product configurations grows exponentially with the number of links.

**Relative accuracy on the logarithmic trajectory.** Fix the physical period, the time and mass choices in equation (6) of the [October class comparison](../../october/terminal_ward_sign.md). Since $0\le W-W_J\le\eta W$, equation (1) directly gives
$$
 \frac{|Q(YW_J)-\int YW\,dH|}{|\int YW\,dH|}
 \le\eta\,\frac{\mathbb E_{\rm g}^{\otimes k}|Y|}
                      {|\mathbb E_{\rm g}^{\otimes k}Y|} .
 \tag{3}
$$
With $J=\lceil V\beta^{-3/2}\rceil$ the factorial bound gives $\log\rho\le-(J+1)\log[(J+1)/(2e\beta)]+\log 2$ for all sufficiently large meshes. Since $\log(J/\beta)/\log J\to1$ and $\log V/(J\log J)\to0$, eventually $\eta\le e^{-(3/4)J\log J}$. The logarithm of the last ratio in (3) is at most $CV\beta^{-2/3}(1+\log\beta)^6=o(J\log J)$ for almost every fixed mass displacement. Thus the relative error is at most $e^{-(J\log J)/2}$ there. For all interior times simultaneously the corresponding bound follows with $J=\lceil V\beta^{-1/2}\rceil$ and the all-time estimate in the same comparison. The cubature preserves the original physical numerator and denominator signs on those mass sequences. Their opposite-sign endpoints with a nonzero fitting determinant have yet to be found.

**One-link replay.** Fix the six incident staples to identity and $\beta=8$. With $y=(1+x)/2$, its Haar moments obey $\int y^{j+1}/\int y^j=(2j+3)/(2j+6)$. Raise the degree-64 plaquette sum to the sixth power, integrate this polynomial times $2(1-y)$ or $4y(1-y)$ and divide by its mass. An independent Bessel calculation in the original positive conditional law gives
$$
 \begin{aligned}
 3108375255072/10^{14}
 &<\mathbb E(1-x)=1-I_2(48)/I_1(48)<3108375255073/10^{14},\\
 6055726546557/10^{14}
 &<\mathbb E(1-x^2)=I_2(48)/(16 I_1(48))<6055726546558/10^{14}.
 \end{aligned}
$$
Differentiation of the normalized one-link Haar mass gives the first Bessel ratio. Integrating the derivative of $(1-x^2)^{3/2}e^{48x}$ on $[-1,1]$ gives $48\mathbb E(1-x^2)=3\mathbb E x$. Both independent bounds lie inside the intervals from the six truncated plaquette factors. [Rational replay](check_fine_ward_cubature.py)

[Independent review of the degree, rational enclosures and thermal pilot](fine_ward_cubature_review.md) · [Second moment and termination on the selected sequence](independent_ward_sign.md)

**A mass interval at one cutoff.** Fix a rational stiffness. For each original insertion $Y(m)$ the combinations $Q(Y(m)W_J)$ and $Q(Y(m)^2W_J)$, after division by the common positive plaquette constant, are rational polynomials in the bare mass $m$. Each field contributes at most $6V$ mass factors, by the size of the Majorana Pfaffian. Interpolation at $12kV+1$ distinct rational masses suffices for all the coefficients, including the squared moment. From these form the rational polynomial
$$
 (2+\eta)^2 Q(Y(m)W_J)^2-\eta^2Q(W_J)Q(Y(m)^2W_J),
$$
removing the known positive exponential factor. Strict positivity throughout a closed rational interval is certified by positive values at its ends and zero real roots in its interior, tested by a Sturm sequence; a positive constant is included. Apply this to the fitting determinant and the required mixing projection. Apply the sign test for the numerator at the two ends only. Opposite certified numerator signs give a zero in the interval, by continuity, with the certified nonzero fitting and mixing there. If such strict margins hold at a fixed finite lattice, this procedure succeeds at sufficiently large $J$: $W_J$ converges uniformly to $W$, the mass interval is compact, and the physical polynomials and their squares are bounded there. One may similarly test a derivative insertion on the interval to certify uniqueness when a strict derivative margin exists. For the selected October couplings this is an arithmetic statement given the actual coupling; a calculation with a rational approximation also needs an enclosure for the coupling error. The physical-source estimates along a sequence of certified intervals are a separate B08 requirement.

Keeping only the temporal seam and adjoining slices gives the exact mass and stiffness polynomials in at most $\exp[CN^3\log(2+J)+C\log(2+V)]$ arithmetic operations. [Local factors, dimension counts and rational interpolation](fine_ward_surface_contraction.md)
