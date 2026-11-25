# Smoothing the curvature term in the four-dimensional Wilson singular count

Write $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, and work on [the compatible cofinal cubical tori](critical_mass_subpole_signed_chessboard.md). For any nonnegative thresholds $u_N=o(\beta^{-1/4})$ the original Wilson matrix satisfies
$$
 \frac{\beta}{V}\,\mathbb E\sup_{0\le d\le1/2,\ z\in U(1)^4}
       \#\{s_j(D_{-d,z})\le u_N\}\longrightarrow0.                    \tag{1}
$$
Here all singular values are counted with multiplicity. The input is pure Wilson probability, the actual nonnegative zero-mass thermal sea, or the normalized positive weighted maximum of all undivided sea comasses with pair weight $c/\beta$ at any original real sea seam and any prescribed strict-subpole sea mass. Constants in the last choice are those of the signed theorem. At the scale $u_N=t\beta^{-1/4}$ with fixed $t>0$, the left side instead has upper limit at most $C t^4$. No change of action or sea mass is made in these estimates: the smoothing below supplies comparison matrices on the original gauge configurations.

**A covariant smoothing step.** Orient each positive link $e$ from its initial vertex to its forward neighbor. For each of its six incident plaquettes use the ordered holonomy starting at that vertex and first traversing $e$ forward; write this holonomy as $U_{p(e)}$. Update every link simultaneously by
$$
 U_e\longmapsto
   \exp\!\left[-\frac1{16}
         \sum_{p\ni e\;\mathrm{incident\ faces}}
                \frac{U_{p(e)}-U_{p(e)}^*}{2}\right]U_e.
 \tag{2}
$$
The exponent is anti-Hermitian and traceless in the original defining $SU(2)$ representation. The update preserves $SU(2)$ and ordinary vertex gauge covariance. Write $U^{(n)}$ for $n$ iterations, at first with $n$ fixed. This is a test deformation of the links, with the Wilson operator still in its original normalization.

In the weak-coupling chart the first variation of the six faces in (2) sums to $d^*d$ on edge potentials, where $d$ is the ordinary oriented lattice curl and the adjoint uses counting measure on positive faces and links. Each contribution has the incidence sign of $e$ on its face; starting with $e$ implements precisely that sign. Thus the linearized update of the curls is $I-dd^*/16$. At nonzero momentum $k$ the Fourier multiplier of $dd^*$ on exact two-cochains is $2W(k)=4\sum_{i\;\mathrm{axes}}\sin^2(k_i/2)$. This follows from the wedge and contraction of the lattice gradient vector. Its exact two-cochain space has dimension three. In the [actual microscopic Maxwell law](full_absolute_curvature_law.md) each of the three Pauli-color curls has covariance the orthogonal projector onto this space.

Consequently
$$
 \lim_{N\to\infty}\frac{\beta}{V}\,
   \mathbb E\sum_{p\;\mathrm{positive\ faces}}
                     \|I-\operatorname{Ad}U^{(n)}_p\|^2
  =36\int_{[-\pi,\pi]^4}
          (1-2W(k)/16)^{2n}\,\frac{d^4k}{(2\pi)^4}.                \tag{3}
$$
The matrix norm here is the operator norm. For a fundamental quaternion with vector part $v$, the adjoint chord is exactly $2|v|$, giving the factor four besides the three colors and the rank three. To apply the microscopic law, fix a tree frame over the finite neighborhood read by (2) and its iterates. Each tree-reduced link is a product of the transported plaquettes of a fixed filling. On bounded sets of the scaled curls with positive real plaquette parts each link has a uniform linear expansion and $O_n(\beta^{-1})$ remainder. Changing the potentials by a gradient does not change the first-order curl. The finitely many updates can therefore be Taylor-expanded on that chart. At $n$ iterations the limiting rescaled curl vector is exactly the stated multiplier applied $n$ times to the original Maxwell field.

For moment convergence, one original fundamental plaquette chord squared is twice its trace defect. Its scaled square has a uniformly bounded exponential moment at a fixed positive exponent on the positive common lift by [the temporal plaquette estimate and the all-seam comparison](critical_mass_subpole_twist_crossing.md), and likewise in pure gauge. This single-face estimate uses every $K>0$; a whole-lattice hard cutoff is unnecessary. Each updated link differs from the preceding one by at most a fixed constant times the sum of its six preceding plaquette chords. This follows from $\|e^X-I\|\le\|X\|$ for anti-Hermitian $X$, and the unitary chord bound on the skew part of each plaquette. Telescoping the four unitary factors of an updated plaquette controls its chord by the previous chord plus its four link changes. By induction both the final local chord and the link displacement from the original field are bounded by $C_n$ times a sum of finitely many original chords. Their scaled moments of all fixed orders are bounded. The same estimates transfer to the weighted maximum comass law: on unmarked fields its density equals the original positive vacuum, and on the marked set the weighted numerator and the lift each cost $Ce^{-c\beta^2}$ relative to the signed vacuum. After any fixed polynomial rescaling the bounded link functions still have negligible discrepancy. The normalized thermal absolute vacuum at the same sea mass obeys the microscopic Maxwell law; comparison with the common lift gives that law for the translated local tests above, uniformly in the translate and the spin seam. This also proves uniform integrability in (3). Its right side tends to zero as $n\to\infty$ by dominated convergence, since $0\le 1-2W/16<1$ off zero momentum.

**Comparison of singular counts.** The difference of the Wilson matrices on $U$ and $U^{(n)}$ consists of the eight nearest-neighbor hops. Sitewise adjoint link changes times the common shifts and bounded spin projectors give, for each fixed $p>4$, a Schatten bound
$$
 \mathbb E\sup_{d,z}
     \|D_{-d,z}(U)-D_{-d,z}(U^{(n)})\|_{S_p}^p
                          \le C_{n,p}V\beta^{-p/2}.                 \tag{4}
$$
Indeed a diagonal multiplication has its $p$th Schatten sum bounded by twelve times the sum of the site norms to the $p$th power; right or left unitary shifts preserve that norm. The triangle inequality for the eight summands and the link-displacement estimate prove (4). Its deterministic upper is independent of the mass and of all twist phases. For fixed $a>0$, put $v=a\beta^{-1/4}$. Remove the right singular subspace of this difference above $v$. Its rank is bounded by $v^{-p}$ times the left integrand in (4), hence its expected rank divided by $V/\beta$ tends to zero. On its orthogonal complement a right singular test below $u_N$ for the original matrix costs at most $u_N+v$ for the smoothed matrix. The min–max principle gives the original count at most the removed rank plus the smoothed count.

The [curvature bound for the Wilson square, equation (1)](../mass_root/wilson_curvature_singular_rank.md) bounds the latter count by a constant times
$$
 1+\sum_{p\;\mathrm{positive\ faces}}\|I-\operatorname{Ad}U^{(n)}_p\|^2
          + V\big((u_N+v)^2-d^2\big)_+^2 .
$$
The proof counts full spin-color multiplicity up to a fixed factor, and applies to arbitrary unitary spin phases: scalar phases cancel from every elementary commutator, and the covariant-Laplacian heat bound uses unitary domination by the scalar periodic walk. Pairing of the singular values at complex twists is unnecessary. The displayed upper is bounded independently of $d$ by replacing the final scalar factor by $(u_N+v)^4$. Multiply by $\beta/V$ and take $N\to\infty$, then $n\to\infty$ using (3), and finally $a\downarrow0$. This proves both statements. In particular, for the zero-mass sea the count at $u_N=2A\sqrt{\log\beta/\beta}$ is $o(V/\beta)$ in probability, with a deterministic little-oh threshold chosen by Markov's inequality. This statement concerns the full number of small pairs and preserves the possibility of individual physical-scale singular modes.
