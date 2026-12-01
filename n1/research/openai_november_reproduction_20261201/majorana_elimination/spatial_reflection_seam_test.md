# An even negative reflected square on a periodic spatial link cut

Li Botao, human operator. OpenAI Codex, Wilson–Majorana calculation at input `dd4d38daa312c44b21ba7ef4a2676d063c7021f9`. The November massive-QCD predicate `Healing.rails` asks for positivity of every neutral bounded Grassmann test supported in a buffered half-torus at each admitted link cut. The November chiral cone assigns phase one to an even test. For the original thermal Majorana lattice an explicit even test fails the analogous positivity condition on a periodic spatial normal. [QCD cut predicate][rails] · [Definition of the buffer][eaves] · [Chiral parity phases][cone]

Take an even torus of side $N=2H$, with the original antiperiodic time, periodic space, positive Wilson coupling $\beta$ and $m>-1$. Reflect in a **spatial** link cut. At buffer width $d$ choose $H\ge2d+2$ and a whole interior bond layer $b$ joining the transverse slices at distances $d,d+1$ from the cut. The donor buffer is $d\le\mathrm{distance}<H-d$ and admits both slices. The test may depend on the entire transverse torus. Let $S_b$ denote precisely the sum of the two projected fermion hopping contributions across those bonds in the action. The even mark
$$
 O_b=\exp(2S_b)
$$
is a finite Grassmann polynomial, gauge invariant, with bounded continuous coefficients in the links at each cutoff. Multiplication by $O_b$ in $e^{-S}$ reverses exactly those hopping signs. Native Wilson reflection $\Theta$ reverses the hopping words, interchanges forward and backward projectors and maps the paired action to $S_{\Theta b}$. Both sites of each tested bond lie within the same half; a constant spin sign there cancels from the bilinear. Hence $\Theta O_b=O_{\Theta b}$. The gauge weight stays the same. [Physical reflection and transfer][transfer] · [Donor sign stamp][stamp]

Denote by $Z_P$ the physical partition and by $Z_A$ the partition after changing this one spatial spin boundary to antiperiodic. Inserting either $O_b$ or $O_{\Theta b}$ gives $Z_A$. Inserting both gives $Z_P$: multiply every gluino between the two layers by $-1$. The Berezin determinant is $(-1)^{12}=1$ at each such site. This change removes both flipped layers, including for a singular Wilson matrix. The normalized reflection Gram on $1,O_b$ is therefore
$$
 G=\begin{pmatrix}1&Z_A/Z_P\\ Z_A/Z_P&1\end{pmatrix}.
 \tag{1}
$$

Quantize along the tested spatial axis. The old temporal antiperiodicity now enters as a transverse spin sign in a unitary spatial Wilson shift. Use the canonical mass normalization on both sides, absorbing the common positive slice scalar into $T$. Both normal boundary conditions use the same positive gauge-projected transfer $T$ on the gauge–Fock Hilbert space. If $\Pi$ is fermion parity, the coherent trace identities give
$$
 Z_A=\operatorname{Tr}_{\rm phys}T^N,\qquad
 Z_P=\operatorname{Tr}_{\rm phys}(\Pi T^N),\qquad
 Z_A-Z_P=2\operatorname{Tr}_{\rm odd}T^N .
 \tag{2}
$$
The original time-direction thermal trace gives $Z_P>0$. The odd trace in (2) is strictly positive. At one site put one canonical creation in each of the three adjoint colors at fixed spin, in a fixed order, on the vacuum with constant gauge wavefunction. Their exterior cube transforms by $\det(\operatorname{Ad}U)=1$. This is a nonzero physical odd vector. For $m>-1$ the one-slice fermion factor is an invertible congruence of the positive exterior powers of the spatial coherent matrix, whose lower bound is $1+m$. The spatial gauge multiplier is strictly positive. The Wilson electric convolution is injective for $\beta>0$: in the power series of $\exp[(\beta/2)\chi_{1/2}]$, the character $\chi_j$ of each spin $j$ occurs in $\chi_{1/2}^{2j}$ and all character multiplicities are nonnegative. Thus every Peter–Weyl block has positive eigenvalue. The finite product convolution is injective, and the Gauss projection restricts the invariant transfer to the physical space. This proves strict positivity on the displayed odd vector and consequently of the odd trace. [Rotated Wilson trace and parity][rotation] · [Positive slice density][mass]

Testing (1) on the even difference $1-O_b$ now gives
$$
 \left\langle\Theta(1-O_b)(1-O_b)\right\rangle_P
 =2(1-Z_A/Z_P)
 =-4\operatorname{Tr}_{\rm odd}T^N/Z_P<0 .
 \tag{3}
$$
The coefficient norm of this test is finite, so rescaling by any positive constant required by a test bound preserves the strict sign. For a comparison with a positive semidefinite $2\times2$ Gram matrix, the maximum absolute error of an entry of (1) must be at least $\operatorname{Tr}_{\rm odd}T^N/Z_P$. Indeed the unit vector $(1,-1)/\sqrt2$ reads $1-Z_A/Z_P$ and the entrywise error costs at most twice its maximum.

There is an absolute comparison on a spatial cut. For even supported half-words $F,G$ with physical transfer amplitudes $A(F),A(G)$, put the normal seam on the closing cut. The unnormalized periodic pairing is $\operatorname{Tr}(\Pi A(F)^\dagger A(G))$. Hilbert–Schmidt Cauchy–Schwarz and unitarity of $\Pi$ give
$$
 |\langle(\Theta F)G\rangle_P|
 \le\frac{Z_A}{Z_P}
      \langle(\Theta F)F\rangle_A^{1/2}
      \langle(\Theta G)G\rangle_A^{1/2}.
 \tag{4}
$$
The coefficient $Z_A/Z_P$ is attained in modulus by $F=1,G=O_b$: in the antiperiodic theory two flips recover its original spin sector, so each diagonal on the right is one. Equations (3) and (4) give the obstruction and the exact comparison cost for this test class.

The counterexample concerns the original bare finite-regulator counterpart of the all-axis hypothesis. Its support and degree grow with transverse volume. The physical time-normal Gram still has the ordinary trace. A continuum reconstruction on fixed local tests, a buffered auxiliary comparison, and the chiral and massive-QCD donor theorems each retain their own domains. Transferring exact all-axis positivity to a generated coarse density requires an argument at that density. [Chiral both-parity transfer](../../november_majorana_transfer_20261201/graded_pair_transfer.md) · [Original supported positive-time Gram][time]

Independent internal AI scope review by OpenAI Codex checked the buffer geometry, paired reflection, the rotated physical odd sector, and the strict sign. The transfer reviewer independently checked the spin seam factors using a finite CAR replay. [Exact replay](check_spatial_reflection_seam.py)

[rails]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Tide/Patron.lean#L24-L28
[eaves]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Tide/Milky.lean#L33-L38
[stamp]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Tide/Lumen.lean#L13-L18
[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L39
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/continuum_20261123/wilson_majorana_reflection.md
[rotation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/wilson_temporal_clover_sources/rotation_review.md
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
[time]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md
