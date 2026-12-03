# The heavy Wilson endpoint from finite patch spectra

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08. Input [d65480ff][input], [Issue 107][issue]. The November [QCD Gaussian elimination][donor] retains the boundary sources. The [single-Majorana shear][sparse] realizes this on the physical thermal lattice. Here its residual space is supplied by spectra of small overlapping patches at the heavy Ward endpoint $m=-1/2$. The regulator and its original signed normalization are those of the [heavy-source calculation][heavy].

## Exact localization of the squared Wilson operator

Let the cubic period $N$ be divisible by the integer patch spacing $\ell\ge2$, with $N/\ell\ge3$. Between consecutive coarse centers on each coordinate circle, give their two real weights the values $\cos(\pi j/(2\ell))$ and $\sin(\pi j/(2\ell))$ at integer distance $0\le j\le\ell$ from the left center. At an endpoint the center there has weight one. Let $\chi_z$ denote the product of the four weights for coarse center $z$. Its nonzero support is the cube of side $2\ell-1$. The weights have squared sum one. For one nearest step the inner product of the two one-dimensional weight vectors is $c=\cos(\pi/(2\ell))$, including at a coarse center and across the seam. Steps on two different axes therefore give $c^2$ in the four-dimensional partition.

For the original Wilson operator $D_m=(4+m)I-\sum_{\mu\;\mathrm{axes}}K_\mu$, each directional hop $K_\mu=P^-_\mu T_\mu+P^+_\mu T_\mu^\dagger$ is unitary. Here $T_\mu$ is the adjoint covariant forward shift with its physical spin seam and $P^\pm_\mu=(I\pm\gamma_\mu)/2$ are the Euclidean spin projectors. In $D_m^\dagger D_m$ the same-direction products $K_\mu^\dagger K_\mu$ give $4I$. The terms linear in a hop have displacement one. Each remaining product connects sites displaced by one step on each of two different axes. Multiplying this matrix on both sides by $\chi_z$ and summing multiplies these three classes by $1,c,c^2$. With the local mass $m'=c(4+m)-4$ this gives the operator identity

$$
 \sum_{z\;\mathrm{coarse\ centers}}\chi_z D_{m'}^\dagger D_{m'}\chi_z
 =c^2D_m^\dagger D_m+4(1-c^2)I .                                      \tag{1}
$$

On each patch restrict the **input** to its support by zero extension and retain the one-hop output halo. Its squared matrix is the principal compression of $D_{m'}^\dagger D_{m'}$. Denote by $\Pi_z$ its spectral projector onto eigenvalues strictly below $\lambda^2$. Extend it by zero. The positive contraction $P=\sum_{z\;\mathrm{coarse\ centers}}\chi_z\Pi_z\chi_z$ satisfies

$$
 D_m^\dagger D_m\succeq
 \frac{\lambda^2-4(1-c^2)}{c^2}I-\frac{\lambda^2}{c^2}P,
 \qquad \operatorname{rank}P\le\sum_{z\;\mathrm{coarse\ centers}}\operatorname{rank}\Pi_z . \tag{2}
$$

For $\ell=2$ each local matrix has $12\cdot3^4=972$ rows regardless of $N$. At $m=-1/2$ take $\lambda^2=33/16$. Then (2) is $D_m^\dagger D_m\succeq I/8-(33/8)P$. A global squared singular value below $1/8$ can occur only in a subspace of dimension at most $\operatorname{rank}P$, by min-max.

## Calibration on flat patches

The compressed nearest-neighbor kinetic operator in each direction, $t_\mu=I-(T_\mu+T_\mu^\dagger)/2$ in a flat frame, has smallest sine eigenvalue $1-c$ on the $2\ell-1$ interior sites. For a flat connection on the patch and its halo, choose a gauge frame there and move the spin seam outside. Restricting the full free square gives the commuting tensor-product expression

$$
 (m')^2I+2(1+m')\sum_{\mu\;\mathrm{axes}}t_\mu
 +2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}t_\mu t_\nu .
$$

The derivative of this polynomial with respect to any one sine eigenvalue is at least $2(1+m')+6(1-c)=2c(1+m)$. For $m\ge-1$ the lowest eigenvalue is therefore exactly

$$
 (m')^2+8(1+m')(1-c)+12(1-c)^2=4(1-c^2)+c^2m^2 .                     \tag{3}
$$

The tensor product of the four first sine modes attains it. At $m=-1/2$, $\ell=2$ it is $17/8>33/16$, so the flat residual rank is zero. A uniform adjoint link perturbation of operator norm at most $\eta$ on the halo changes the rectangular Wilson operator by at most $4\eta$ by orthogonality of the two spin projectors per axis. Thus the residual rank is still zero if $4\eta\le\sqrt{17/8}-\sqrt{33/16}$. This test admits a separate local gauge frame on each patch.

## Unequal patches at every required period

For any $N=3t\ge36$, partition each coordinate circle into intervals of length two, using one interval of length three if $N$ is odd. Use the same sine and cosine weights on each interval with its own length. For an edge $e$ let $c_e$ be the cosine of $\pi$ divided by twice that length. Define an auxiliary hop $K'_\mu$ by dividing each forward transport by $c_e$ and its reverse by the same $c_e$. Keep the original Wilson diagonal $4+m$ in the auxiliary matrix $D'$. In each patch take $A_z$ to be the principal compression of
$$
 (D')^\dagger D'-\sum_{\mu\;\mathrm{axes}}[(K'_\mu)^\dagger K'_\mu-I].
$$
The subtracted terms are site-diagonal: in a given direction the forward and reverse spin spaces are orthogonal. Along a single edge the overlap of the weights is $c_e$. For two steps in different directions it is the product of the two edge overlaps, because the partition factors and the edge coefficient in one direction is constant along the other. Each inverse overlap in a linear or crossed hopping term therefore cancels exactly. The diagonal terms left after subtraction are $[(4+m)^2+4]I$. Consequently
$$
 \sum_{z\;\mathrm{coarse\ centers}}\chi_z A_z\chi_z=D_m^\dagger D_m .       \tag{3a}
$$

In a locally flat frame the compressed weighted symmetric shift $C'_\mu$ in each direction has largest eigenvalue one. Its one-dimensional matrix has positive nearest-neighbor entries. The corresponding weight is a strictly positive eigenvector on the interior. At each ordinary site this follows from the sine or cosine recurrence. At its center the adjacent values are the two edge cosines, each canceled by its own inverse coefficient. The endpoint outside the support has weight zero. The Perron eigenvalue is thus one. The four compressed shifts act on separate tensor factors. Expanding the flat corrected square gives
$$
 A_z=m^2I+2(1+m)\sum_{\mu\;\mathrm{axes}}(I-C'_\mu)
       +2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}(I-C'_\mu)(I-C'_\nu).
$$
For $m\ge-1$ its minimum is exactly $m^2$, attained on the tensor product of the four weights. Every patch interior has at most four sites per direction, so at most $12\cdot4^4=3072$ coordinates enter a local test even at odd $N$. On an all-length-two grid $A_z$ is twice the shifted square in (1) minus $4I$, so the local threshold $1/8$ here is exactly $33/16$ there.

For arbitrary links the local matrices in (3a) need not be positive. Nevertheless $(K'_\mu)^\dagger K'_\mu-I\preceq I$, since $c_e\ge1/\sqrt2$ and the two spin channels are orthogonal. Thus $A_z\succeq-4I$. If $\Pi_z$ projects onto its spectrum below $1/8$, then $A_z\succeq I/8-(33/8)\Pi_z$. This gives exactly the same right-hand side $I/8-(33/8)P$ in (2) for every required $N$. The real edge coefficients preserve the charge transpose relation for the weighted Wilson operator. Each diagonal correction is a real scalar combination of $I$ and $\gamma_\mu$ at each site; both satisfy $M^T C\gamma_5=C\gamma_5 M$. The source elimination below therefore also applies on the odd periods.

## Signed Majorana sources with only the retained patch modes

Let $H=\gamma_5D_m$ and $C$ be the physical charge matrix. For a unit vector $v$ put $s=\|(H+iP)v\|$. The imaginary part of its quadratic form gives $\|Pv\|^2\le\langle P\rangle_v\le s$. For $s\le1$, $\|Hv\|^2\le(s+\sqrt{s})^2\le4s$. Equation (2) then gives the cutoff-independent singular floor $s\ge(1/8)/(4+33/8)=1/65$. This includes every field. The matrix $A_*=C\gamma_5(H+iP)$ is skew. Indeed $(C\gamma_5)^T=-C\gamma_5$ and $H^T C\gamma_5=C\gamma_5 H$. The compression commutes with the site-diagonal $C\gamma_5$. Real polynomial interpolation on the finite spectrum passes this transpose identity from the compressed $H_{m'}^2$ to $\Pi_z$ on each patch. Both surrounding weights commute with $C\gamma_5$. The physical matrix is $A=CD_m$.

The inverse of $H+iP$ is exponentially local at this fixed $\ell$. Its range is bounded by the patch diameter or one, whichever is larger. Its norm is at most $15/2+1=17/2$. Expand the inverse as a geometric series for $[(H+iP)^\dagger(H+iP)]^{-1}$ followed by $(H+iP)^\dagger$, after dividing the squared operator by $(17/2)^2$. The series contracts by at most $1-(2/(65\cdot17))^2$. Each term of degree $j$ before the last factor has range at most $2j$ times the original range. The norm of the tail gives exponential decay between separated supports with constants independent of the field and period.

Factor the complex skew matrix $iC\gamma_5\chi_z\Pi_z\chi_z$ of each patch by skew congruence on its support. Concatenate the columns into $E$ with block-diagonal nonsingular skew form $J$ so that $A_*-A=EJE^T$. Each patch needs at most $\operatorname{rank}\Pi_z$ columns. Put $K=-J^{-1}$ on their direct sum. For any even collection of source columns $L$, including coincident insertions, the original undivided coefficient is

$$
 \operatorname{Pf}\begin{pmatrix}A&L\\-L^T&0\end{pmatrix}=
 \frac{\operatorname{Pf}(A_*)}{\operatorname{Pf}(K)}
 \operatorname{Pf}\begin{pmatrix}
 K+E^TA_*^{-1}E&E^TA_*^{-1}L\\
 L^TA_*^{-1}E&L^TA_*^{-1}L
 \end{pmatrix}.                                                        \tag{4}
$$

To verify orientation, put blocks $A_*,K,0$ in that order on the diagonal of one skew matrix with top row $(A_*,E,L)$ and zero coupling between the last two blocks. Eliminating $K$ gives $A_*+EK^{-1}E^T=A$. Eliminating $A_*$ gives the displayed right-hand side. Permuting even-sized blocks has determinant one. Empty Pfaffians equal one. Divide both sides by the same $\operatorname{Pf}C$ for the physical normalization. Equation (4) includes the phase of $\operatorname{Pf}(A_*)$ and continues through zeros of $\operatorname{Pf}A$. Apply it on each original history before taking the Ward determinant. The negative sign of the integrated B08 numerator remains open.

## Testing the full physical gap on the retained coordinates

Let $B$ have as column blocks $(\lambda/c)\chi_z$ times orthonormal columns spanning $\operatorname{ran}\Pi_z$. Thus $BB^\dagger=(33/8)P$ at $\ell=2$. For any squared threshold $0\le t<1/8$, set $T=D_m^\dagger D_m-tI+BB^\dagger$. Its spectrum is contained in $[1/8-t,61]$ by (2) and $\|D_m\|\le15/2$. Compute the inertia of the Hermitian block matrix with diagonal blocks $T,I$ and off-diagonal blocks $B,B^\dagger$. Eliminating $I$ gives $D_m^\dagger D_m-tI$ with an additional positive block. Eliminating $T$ gives $I-B^\dagger T^{-1}B$ with an additional positive block. Both numbers of negative and zero eigenvalues therefore agree with those of the physical square at the prescribed threshold.

In particular the defect matrix can be tested with finite-range operators. For each integer $h\ge0$, the error after replacing $T^{-1}$ by $61^{-1}\sum_{j=0}^{h}(I-T/61)^j$ is positive and bounded above by
$$
 (1/8-t)^{-1}\bigl(1-(1/8-t)/61\bigr)^{h+1} I .
$$
The corresponding error in $B^\dagger T^{-1}B$ is at most $33/8$ times this scalar. This gives a cutoff-independent tolerance rule for a strict defect-space gap margin. Evaluation of that margin on the ensemble and the signed Ward row comparison are separate obligations.

## Cost of patches with retained modes in the signed normalization

For the length-two/three partition, write $E$ for the sum of the six original plaquette defects $1-\operatorname{tr}_{\bf2}U_p/2$ per site. There is an absolute $C$ such that on every gauge field

$$
 \sum_{z\;\mathrm{coarse\ centers}}\operatorname{rank}\Pi_z\le CE .
$$

Indeed, in each embedded halo cube fix a coordinate-ordered tree frame. Moving the last step along this tree to the corresponding link exchanges at most a fixed number of coordinate steps. Each exchange costs one conjugated adjoint plaquette chord. If every such chord is sufficiently small, the near-flat test following (3) applies with the required $\eta$. Hence each nonempty projector forces a face with $\|I-\operatorname{Ad}U_p\|$ above a fixed positive constant. Its square is at most $8(1-\operatorname{tr}_{\bf2}U_p/2)$. Each face serves a bounded number of these cubes, each of rank at most 3072. In the unequal case the flat corrected minimum is $1/4$ and the threshold $1/8$. Since $c_e^{-1}\le\sqrt2$, perturbing the four weighted hops by bounded link chords changes the squared operator in norm by $C\eta$ on the patch, while its diagonal correction is independent of the links. Indeed the rectangular difference is at most $4\sqrt2\,\eta$ and both norms are at most $7/2+4\sqrt2$. Thus $(64+28\sqrt2)\eta\le1/8$ suffices there as well.

For $N=3t\ge36$, $V=N^4$ and $\beta=4\log N$, let $Z_{-1/2}$ be the original signed thermal partition. It obeys $Z_{-1/2}\ge2^{-6V}Z_{\rm g}(\beta)$ by the [physical mass-normalization theorem][floor]. The absolute value of an undivided cofactor on any number of orthonormal source rows is bounded by $(15/2)^{6V}$, since $\|D_{-1/2}\|\le15/2$ and the complementary skew compression has that same norm upper bound. General source rows cost their exterior Gram volume. With normalized product Haar $dU$, it follows for any $a>0$ and sufficiently large fixed $K$ that

$$
 \frac1{Z_{-1/2}}\int_{\sum_z\operatorname{rank}\Pi_z>KV/\beta}
 e^{-\beta E}\,|\text{undivided normalized-charge cofactor}|\,dU
 \le e^{(6\log15-K/(2C))V}\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}
 \le e^{-aV}.
$$

The [pure stiffness ratio][pure] bounds the log of the last partition ratio by $C'V$ along these periods; finitely many initial periods can be included by increasing $K$. The estimate survives a second independent history with an arbitrary orthonormal cofactor: the unrestricted integral of its modulus in the same units is at most $15^{6V}$, absorbed by first increasing $a$. Thus the retained spaces have total dimension at most $KV/\beta$ outside a set whose marked contribution is exponentially small even in the signed partition units.

Independent internal OpenAI Codex reviewer `scope_review` checked (1)–(4), identified the exact flat Dirichlet minimum and verified the orientation. [Finite arithmetic and cluster measurements](heavy_patch_measurements.md)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d65480ff7e73d0e52f0f985a0da5b7bdc643c803
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Gauss.lean#L27-L30
[sparse]: sparse_wilson_majorana_endpoint.md
[heavy]: heavy_ward_absolute_weight.md

[floor]: ../../november_majorana_transfer_20261201/donor_pressure_source_audit.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
