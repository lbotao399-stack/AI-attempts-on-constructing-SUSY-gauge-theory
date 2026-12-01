# E08: finite physical low-energy rank gate, without amputating source slabs

This note uses the original Wilson–Majorana thermal transfer (the C14 same-denominator construction), not a fixed-field clover matrix. It gives a finite constructive test and rigorous cut-off error in its vacuum transfer part, but does not establish rank two or a uniform E08 estimate.

## Physical slab, grading, and Gram

Take the actual compact $SU(2)$ four-dimensional lattice, with a spatially periodic slice and original thermal fermion seam. For $|m|\le1/2592$, the C14 construction gives $T=K^{1/2}A K^{1/2}$ on the Gauss singlets, with $A=v F_B\succeq0$. Keep the same scalar normalization in defined slab insertions and in $Z=\operatorname{Tr}(T^{N_t})$; rescaling $T$ by a positive scalar is permitted only when an $\ell$-step slab scales by its $\ell$th power. The seam means an **ordinary** Fock trace, not a parity-twisted trace. $T$ commutes with fermion parity $\Pi_F$.

For each of the two original E01 quotient representatives, a marked slab $D_i$ of common integer width $\ell$ is defined as follows: introduce its complete unaltered source into the original coherent-state path integral for those $\ell$ consecutive transfer factors and extract the linear coefficient with open temporal boundary states. Use full clover, derivative and color contractions, and sum all time translates required by the smearing. Include the graded ordering at the ends; define the other insertion by Hilbert adjoint (the reflected Euclidean polynomial is not obtained by simply complex-conjugating the coefficients). Both insertions then flip fermion parity. A centered nearest-neighbor derivative or electric clover must be supported across the appropriate temporal hops; multiplication by a single-slice field is not a valid substitute. This definition requires proof that the resulting slab is bounded or at least that all indicated trace products converge; retain the exact source operator until that check. No inverse of $T$ is needed.

If two complete slabs are separated by $a,b\ge1$ unmarked steps with $a+b+2\ell=N_t$, the reflected separated matrix is exactly
$$
 G_{ij}=\operatorname{Tr}(D_i^* T^a D_j T^b)/Z
       =\langle T^{a/2}D_iT^{b/2},T^{a/2}D_jT^{b/2}\rangle_{\rm HS}/Z .
$$
Apply the same-operator adjoint only once; doubly signed reordering of Grassmann sources does not define this Gram. Coincident EOM/source-contact terms are a separate assay and are not inferred from $G$. The two E01 continuum-jet quotient classes are not by themselves a lower bound on the rank of $G$.

Let $t_*=\|T\|>0$ and set $P_\pm(x)=1_{[x t_*,t_*]}(T)1_{\Pi_F=\pm1}$ for $0<x<1$. Define the *oriented* low block by projecting the positive-parity input and negative-parity output. If $u$ and $v_1,v_2$ are unit even and orthonormal odd trial vectors exactly in these low subspaces, the concrete two-by-two matrix is $W_{ri}=\langle v_r,D_i u\rangle$. Coefficientwise, Parseval and $t_m^a t_n^b\ge(xt_*)^{a+b}$ give
$$
 G\succeq (xt_*)^{a+b} W^*W/Z .
$$
This is valid for any spectral degeneracy and is insensitive to all omitted high-sector signs, because the full reflected object is an ordinary positive Gram. One even state plus two independent odd rows is the minimal *single-input* sufficient test. More generally two even–odd transition rows suffice; they may share neither endpoint, and if both oriented blocks are kept, the reverse-parity transition is a different row. This is a genuinely interacting transfer criterion; it does not follow from E07 pointwise Pfaffians.

If $W$ entries have verified absolute complex errors $e$ and the central numerical matrix is $\widehat W$, the same gate works with $\sigma_{\min}(W)\ge\sigma_{\min}(\widehat W)-2e$. Explicit residual tests avoid relying on approximate energies: for a normalized even or odd $\psi$ and approximate eigenvalue $\widehat t>xt_*$,
$$
 \|(1-P_\pm(x))\psi\|\le \|(T-\widehat t)\psi\|/(\widehat t-xt_*).
$$
One can upper-bound $t_*$, use the corresponding stronger threshold, project the trial states and orthonormalize the two odd rows by their small Gram matrix; entry error before normalization is at most $\|D_i\|(\epsilon_u+\epsilon_{v_r})$. With two approximate orthonormal odd rows, the projection Gram lies between $(1-\epsilon_{v_1}^2-\epsilon_{v_2}^2)I$ and $I$. Gram whitening is valid when the lower end is positive.

## Actual gauge-transfer truncation, not a positive-Pfaffian shortcut

In temporal gauge before the Gauss projection, the one-link temporal Wilson convolution is central, proportional to $e^{\beta\cos\theta}$ with $\beta=4/g^2$, or its normalized kernel $k$. With $\chi_j(\theta)=\sin((2j+1)\theta)/\sin\theta$ and Haar class density $(2/\pi)\sin^2\theta$, integrating the two adjacent Fourier modes gives
$$
 K_j=\frac{I_{2j+1}(\beta)}{I_1(\beta)}, \qquad
 K_j\le\frac{(\beta/2)^{2j}}{(2j+1)!}.
$$
Indeed the unnormalized eigenvalue is $(I_{2j}-I_{2j+2})/(2j+1)=2I_{2j+1}/\beta$; compare termwise series for $I_{2j+1}/I_1$ using $(q+2j+1)!/(q+1)!\ge(2j+1)!$. Convolution by probability has norm one, $K_j\ge0$. For $L_+$ spatial links take $K=k^{\otimes L_+}$. Its spin label projection $P_J$ (all $j\le J$ on each link, full finite Fock) commutes with Gauss, translations, parity, and $K$. On its complement $\|K(1-P_J)\|\le \epsilon_J$, where $\epsilon_J=\min\{1,\sup_{j>J}(\beta/2)^{2j}/(2j+1)!\}$; once $2J+3\ge\beta/2$, evaluate the decreasing tail at $j=J+1/2$. Therefore on the physical singlets
$$
 \|T-P_J T P_J\|\le 2\|A\|\sqrt{\epsilon_J}.
$$
Use $T-P_JTP_J=(1-P_J)T+P_J T(1-P_J)$ and commute $P_J$ through $K^{1/2}$. The bound permits a rigorous residual for a spin-network vector once the finite $P_JTP_J$ entries are enclosed. For the partition upper bound one may use $Z\le\|T\|^{N_t-1}\|A\|\operatorname{Tr} K$, with $\operatorname{Tr} K\le 2^{6V_s}[\sum_j(2j+1)^2 K_j]^{L_+}$ before Gauss projection. These explicit though crude bounds are for fixed finite volume and fixed coupling. They can be very inefficient near weak coupling and give no continuum lower bound by themselves.

## Exact negative controls and next calculation

* Global gauge invariance rules out a one-gluino trial vector on the gauge vacuum: a single creation operator at a site transforms in the adjoint $j=1$, whose Haar projector to singlet is exactly zero. A nonzero free colored Dirac overlap is not a low-energy physical row. The smallest spin networks to try couple the one gluino to the adjoint component of a spatial closed loop based at its site; odd local three-gluino singlets with $\epsilon_{abc}$ are also permitted when the spin/orbital antisymmetry is included. Neither construction establishes low energy or overlap with either E01 representative.
* Exact sectors (momentum, cubic irrep, center flux, fermion parity) must be selected *before* the trial calculation; a mismatch makes the projected row zero. The Gauss projector and thermal time translation cannot be replaced by four-dimensional hypercubic symmetry.
* Compute both source slabs once in the same truncated physical spin-network basis, with full bare/source pins and identical scale. Test two rows in the same allowed energy/parity cut. Minimum deliverable: two certified transfer residuals for odd states and one for the even state, one certified source norm or explicit projected-error bound, positive determinant margin, and the original partition upper bound. The gapless limit, conditioning on retained links, C17/C18, and the remainder of the full E06 Ward pair remain unproved. This note does not assert either original representative has the requisite slab bounds or reported rank.

Inputs: [original E01 thermal basis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/ward/thermal_channels.md), [original E06 action/seam and ordered Ward](../susy-main-assets-next/E07/vendor/current_and_ward.md), [original C14 transfer and normalization links](../susy-main-assets-next/C14/c14_signed_local_mass_insertion.md).

## The two authenticated E01 representatives and a concrete rank trap

The original E01 named representatives are $A_3=\sum_{ij}\gamma^j\operatorname{tr}((\nabla_iF_{ij})\lambda)$ with $i,j$ spatial, and $O_T=\epsilon_{abc}(\lambda^{aT}C\gamma_0\lambda^b)\gamma_0\lambda^c$. The identity modulo smooth jets is not an exact finite statement identifying the whole E06 defect with two sources. Both here are **one spatial time-slice** polynomials: $A_3$ uses only spatial clovers and the two adjacent spatial transports in $\nabla_i$, and $O_T$ is site-local. The full E06 source is not one-slice. External odd marks and reflected coherent boundary order must still be imposed. This distinction saves a multi-step slab for the two-column falsifier only.

Write $P_\pm=(1\pm\gamma_0)/2$. From $C\gamma_0=-\gamma_0^TC$, $P_\pm^T C\gamma_0 P_\pm=0$. Thus the genuine raw $O_T$ always includes one coherent leg of each type, and never has three pure creation or three pure annihilation legs. Canonical changes of basis within each temporal eigenspace do not alter this statement. Ordering gives no linear contact here because the anticommutation contraction is proportional to $\delta_{ab}$ while the three color indices in $\epsilon_{abc}$ are distinct. This is a concrete failure of a naive trial matrix: the gauge vacuum times bare no-particle Fock vector has a zero $O_T$ column in the undressed slice symbol, not a usable independent three-gluino row. Even the local gauge-singlet coherent spin pair $\sum_a c_{x,a,1}^*c_{x,a,2}^*|0\rangle$ is killed by the exact $O_T$ symbol for all four output rows. Neither statement applies directly to the physical thermal ground state or the Gaussian-dressed slab.

A usable *physical trial vector*, not asserted low-energy, is the gauge-invariant two-site even pair
$$
 u(U)=\sum_{ab} c_{x,a,1}^*[\operatorname{Ad}U(x\to y)]_{ab}
                       c_{y,b,1}^*|0\rangle,
$$
where $y$ is a distinct nearest spatial neighbor, and order $x$ before $y$. Gauge equivariance of the open adjoint transporter and of adjoint creation makes $u$ a Gauss singlet. The exact coherent-symbol calculation at $U(x\to y)=1$ has a nonzero $O_Tu$ coordinate for every output spin row (indeed $x$ gains a second creation while $y$ retains one); equivariance and continuity make the actual spatial Hilbert-space vector nonzero. The [exact replay](./e08_thermal_reps.py) fixes a C-Darboux basis and prints the coordinates; it tests a representative's exact original spin/color algebra, not Wilson transfer eigenvectors.

For $A_3$ choose a periodic spatial Cartan perturbation $U_2(x)=\exp(\tau f(x_1)T_3)$ and $U_1=U_3=1$. With $N_1\ge3$ and $f(x_1)=\cos(2\pi x_1/N_1)$, the clover linear part is proportional to the central derivative of $f$ and $\nabla_1F_{12}$ to its second central difference, which is nonzero. No other divergence term occurs. The $A_3$ source has a nonzero creation component on the trial pair on at least one output spin (the color-3 term with spectator color 1 avoids Pauli blocking). It necessarily carries nontrivial individual link-center characters: each clover plaquette has four distinct spatial links on side at least three, and changes sign by each center flip in its footprint; all derivatives use adjoint transport and do not affect the character. The trial pair and raw $O_T$ have the trivial individual-link character. Product spatial Haar defines orthogonal distinct characters, so the two *undressed symbol* vectors are independent on the same Gauss-singlet input. This does not cleanly split the physical transfer, because the spatial Wilson multiplier $v$ is not invariant under individual center flips. Both sources are neutral under genuine global center sheet flips. Projection onto the low-energy band can eliminate or align the rows. 

The smallest defensible physical follow-on is to use this separated pair as an even seed; generate odd variational directions by the actual coherent-source-marked one-step transfer for $A_3,O_T$, then test the residual/margin gate above in the same physical Hilbert space. Nonzero bare symbols are not a positive-Gram low-energy result. The common coherent dressing, source adjoint and explicit norm bound are needed for a numerical certified answer.
