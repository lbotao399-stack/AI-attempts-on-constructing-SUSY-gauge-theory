# Enclosing an unrestricted polynomial source defect on one finite lattice

Fix the lattice, mass, Wilson couplings, source prescription, rotation and compact test. The following two-sided bound covers **every relative-coordinate angular channel** of any specified polynomial Wilson–Majorana source word, at each fixed degree. Its inputs are finite coefficients of the original action and sources. It produces arbitrarily accurate enclosures on an individual finite lattice. The required polynomial degrees and costs can grow rapidly with volume and cutoff. There is no assertion that the enclosed defect tends to zero.

## Inputs from the physical regulator

Write each independent link as a unit quaternion $q_e\in S^3$, with normalized Haar measure. A reversed link is quaternion conjugation. Write $t_p=\operatorname{tr}_{\mathbf2}U_p/2$ for a plaquette. In the canonical action $S=S_W/g^2=\sum_p\beta_p(1-t_p)$, $\beta_p=4/g^2$ in the isotropic convention. With nonnegative plaquette couplings, $0\le S\le B=2\sum_p\beta_p$. This permits explicit temporal/spatial plaquette anisotropy. The same argument applies after subtracting any known constant lower bound from a real polynomial gauge action with known oscillation $B$. Keep the original temporal antiperiodic signs in $D$, the actual mass and hopping coefficients, the fixed Berezin orientation and the single adjoint Majorana law. [Canonical Wilson action and matrix, equations (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/44c89a1f7d6e4ab8d8e8e6228d50ba05534dd0c5/n1/research/november_semichiral_supercurrent_contacts_20261201/supercurrent_semichiral_composite_ward.md#L22-L26)

Let $I(F;U,\chi)$ be the complete finite polynomial insertion with the specified spacetime quadratures. Include all of its renormalization coefficients, additive terms, index contractions, source contact counterterms and mixing on the prescribed trajectory. For several insertions this means the requested coefficient of the full finite source polynomial, retaining Grassmann order and the coincident prescription. Form $I(F^S;U,\chi)$ in the *same* prescription. Compose the test arguments with $R^{-1}$ and use the prescribed Spin lift on every spinor index, with the dual action on charge-conjugate rows and tensor actions on composite indices. The numerical physical mixing matrices stay at their actual cutoff values in each evaluation, so their commutators with the spin action remain. Use an interior chart fitting the lifted supports, or specify the finite-torus test extension explicitly. No change of variables on links represents a general rotation here.

Use coefficient extraction from $\exp(-\chi^T CD(U)\chi/2)$ to form the vacuum $p$ and the difference $d$ of the two *unnormalized* inserted polynomials. Ordered elementary insertions give signed complementary Pfaffians. Finite linear combinations and products of the original link matrices, adjoint transport, clovers, and all finite Grassmann coefficients are polynomials in quaternion coordinates. Computing these polynomials by Pfaffian recursion or by Grassmann top-degree extraction works on singular matrices as well. Then, with $\mathcal H$ the product Haar integral and $Z=\mathcal H(e^{-S}p)$,

$$
 W(F^S)-W(F)=\frac{\mathcal H(e^{-S}d)}{\mathcal H(e^{-S}p)}.
 \tag{1}
$$

The input includes the normalization and mixing data; the method does not find a critical mass or renormalization prescription. It applies to complex sources and both parity sectors. If a physical observable is a finite combination of products of normalized coefficients, e.g. a connected correlator, enclose the joint numerators and the common $Z$ below before taking the specified finite combination.

## Rational Haar moments and enclosure

For one link, any monomial with an odd power in some coordinate integrates to zero. With $k=\sum_i k_i$ the even moments are

$$
 \mathcal H_e\!\left(\prod_{i=0}^3 q_{ei}^{2k_i}\right)
 =\frac{\prod_i(2k_i-1)!!}{4\cdot6\cdots(2k+2)} .
 \tag{2}
$$

Empty products equal one. For the proof take a real standard Gaussian in four dimensions. Its direction is uniform on $S^3$ and independent of its radius, whose $2k$th moment is $4\cdot6\cdots(2k+2)$. The coordinate moments in the numerator factor. Different links integrate independently. Thus (2) evaluates any finite coefficient polynomial exactly over its coefficient field. Only the Haar factors are necessarily rational; physical parameters and arbitrary smooth test samples may be real or complex.

For the polynomial $P=\sum_\alpha c_\alpha q^\alpha$, set $L_P=\sum_\alpha|c_\alpha|$ or use the computable upper bound $\sqrt{\mathcal H(P\overline P)}$ for its absolute Haar integral. Either bound suffices. Define

$$
 J_K(P)=\sum_{j=0}^K\frac{(-1)^j}{j!}\mathcal H(P S^j),\qquad
 E_K(P)=L_P\frac{B^{K+1}}{(K+1)!}.
$$

Taylor's remainder for $e^{-u}$ on $0\le u\le B$ uses $\sup|d^{K+1} e^{-u}/du^{K+1}|\le1$. Consequently $|\mathcal H(e^{-S}P)-J_K(P)|\le E_K(P)$. It is important that $J_K(p)$ contains signed vacuum moments. Put $z=|J_K(p)|$, $e=E_K(p)$, $n=|J_K(d)|$, $f=E_K(d)$. Whenever $z>e$ the promised certificate is

$$
 \boxed{\quad
 \frac{\max(0,n-f)}{z+e}
 \ \le\ |W(F^S)-W(F)|\ \le\
 \frac{n+f}{z-e} .\quad} \tag{3}
$$

The complex defect itself lies in the disk about $J_K(d)/J_K(p)$ of radius $(f+n e/z)/(z-e)$, by subtracting the two ratios. All quantities on the right of the calculation are finite coefficient sums or explicit bounds. At fixed lattice and coefficients the factorial makes both $E_K$ tend to zero. For $Z\ne0$, eventually $z-e>0$, and the lower and upper bounds converge to the actual modulus. With exact coefficients this terminates for every strictly positive requested enclosure width. The conclusion also holds with convergent certified coefficient oracles: at stage $K$ refine finite inner arithmetic until its additive errors are at most $2^{-K}$, using outward intervals also for $L_P$ and the subsequent divisions. Asking for a machine evaluation on an arbitrary smooth test requires its sample values (and any prescribed derivatives) to certified precision. The mathematical inequality itself needs no computability assumption on the test. A nonzero $Z$ gives no usable cost bound uniform in $a$ or volume.

If the integrated coefficient of a specified continuous source is not polynomial, the same procedure works with a supplied uniform approximation $P_*$ and a certified error $\varepsilon$ on the product of link spheres. Add $\varepsilon$ to $E_K(P_*)$ since $e^{-S}\le1$. All mixtures and rotated coefficients must be covered by those errors. A sequence of computable approximants with errors decreasing to zero recovers the finite-width termination statement. Without such data the general algorithmic claim is restricted to polynomial sources. Equations (1)–(3) do not transfer a rate from QCD or establish D10. To conclude D06 one still needs a shrinking upper bound or equivalent decay estimates on the common physical hierarchy. The lower bound can also certify an individual finite-cutoff defect.

## Executed checks

The companion script expands $\operatorname{Re}(U_0 U_1 U_2^{-1} U_3^{-1})$ into all 64 signed quaternion monomials for four independent actual SU(2) links. Termwise application of (2) gives mean zero and second moment $1/4$. For an independent normalization check, the plaquette product is Haar, so its scalar part $t$ has density proportional to $(1-t^2)^{1/2}$. Use gauge weight $e^{-(1-t)}$, numerator $1$ and signed polynomial $p_*(t)=1/16+1-t^2-3t$. Integration of the derivative of $(1-t^2)^{3/2}e^t$ proves the exact ratio $16$. Here $p_*$ changes sign; it is an arithmetic control chosen for its known cancellation. It is not a Wilson–Majorana Pfaffian.

From the task worktree:

~~~text
python3 -I -B n1/research/november_d06_rotation_recovery_20261203/finite_certificate.py
four SU(2) links: 64 plaquette terms, Haar(t) = 0, Haar(t^2) = 1/4
signed single-plaquette control: order 2 unresolved, order 18 encloses 16
enclosure width < 1/1000000; all arithmetic rational
~~~

The executed check uses four independent links and one signed test polynomial. Equation (3) for the full finite Wilson lattice is the analytic result. No full finite-lattice polynomial expansion or physical-trajectory numerical bound was run. [Checker](finite_certificate.py)
