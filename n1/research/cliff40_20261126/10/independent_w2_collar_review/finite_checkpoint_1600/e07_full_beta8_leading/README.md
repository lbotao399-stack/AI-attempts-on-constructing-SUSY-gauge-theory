# Positive full-spatial-Wilson β8 leading variational coefficient

Fixed N_s=N_t=6, normalized physical Wilson gauge Khat from e07_beta8_character_bridge (so Khat 1=1), original magnetic one-particle probe f and real full spatial Wilson weight v=exp(−8 S_spatial). No changes to Khat, its Haar measure, or any of the five spatial weight factors. This is the exact leading hopping coefficient a→0 with a=2κ, not an assertion at m≈0.

Use the constant physical Fock vacuum u on the left and adapt the right *variational test vector* (not the lattice observable): g=h f, where h=v Khat v Khat v Khat 1 is the left vacuum weight including the spatial factor at the magnetic insertion. This is a positive gauge-invariant scalar function. Set R=Khat v Khat v Khat on the physical one-particle sector. The full spatial-weight hopping coefficient is
    lim_{a→0} L(u,g)/a^(5/2) = <h f, R g> = <g,Rg> = ||Khat^(1/2) v Khat g||².
The unmodified BB insertion itself uses the same original f-dependent B_k; only the external right test vector is chosen differently. This makes positivity exact without moving v across Khat or dropping pairing at finite a. The preexisting block expansions give precisely two leading a v right factors and sqrt(a) v f† insertion, and 1·v for both left factors.

Let b=e^(−10368), from at most 648 spatial Wilson plaquettes with action <=2 and β8. Then b<=v<=1 and b³<=h<=1, because Khat is positivity preserving on real scalar gauge functions, Markov, and a positive Hilbert operator. Also ||g||<=||f||. Cauchy with test Khat^(1/2)g gives
    sqrt(<g,Rg>) sqrt(<g,Khat g>) >= <Khat g, v Khat g> >= b ||Khat g||².
Since <g,Khat g><=||g||·||Khat g||, and f is the exact q1^4 eigenvector,
    ||Khat g|| >= |<f,Khat g>|/||f|| >= q1^4 b³ ||f||,
    L0(u,g) >= b² ||Khat g||³/||g|| >= 486 q1^12 b^11.
This lower bound is explicit, strictly positive and valid at β8 with **all** spatial weights. It is overwhelmingly conservative; b^11=e^(−114048), and e²<10 together with q1>4/5 give L0> (486/16)·10^-57024.

Polynomial test variant: use M=10368, y=M−8 S_spatial, and v_d=e^−M sum_{k=0}^d y^k/k!, with 0<=v_d<=v, uniform error δ<=M^(d+1)/(d+1)!. Choose d=199999; using d+1 factorial >=((d+1)/e)^(d+1), δ< (1/5)^200000<10^-100000 by e<3. Put h_d=v_d Khat v_d Khat v_d Khat1 and g_d=h_d f. Convolution maps quaternion polynomials to polynomials of no greater original link degrees (substitute group multiplication before Haar integrating fixed kernel), so g_d is gauge-invariant polynomial of degree <=12d+4. Its finite coefficients may involve Wilson character ratios; if rational coefficients are required they can be approximated afterwards using outward intervals. Uniform difference <=3δ follows by telescoping the three factors; no approximation in the model is made, only in the external test vector. Thus |L0(u,g_d)−L0(u,g)|<=3δ||f||² and at least half the above lower bound remains. The explicit degree makes this a rigorous existence/tractability boundary, not practical dense evaluation.

Finite hopping remainder in the true model is a distinct issue. In particular this proof provides ZERO claim at a≈1/4 (bare mass near 0), no D4 positivity, and no finite β8 mass-deck signed BB numeric lower. No exchanges of β/a limits, no sampling, solving or Git.
