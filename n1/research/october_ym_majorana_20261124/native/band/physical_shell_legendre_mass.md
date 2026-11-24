# A quasilocal mass subtraction at nonzero physical Dirac frequency

Take the actual native compact gauge integral for either fundamental-admissible action, periodic spinors, trivial center background and zero component angles. Use physical length units for the reconstructed anti-Hermitian Dirac operator $\not D$ and the bare mass $m$. Fix $0<\mu_-<\mu<\mu_+$ and a real smooth spectral test $h$ supported in $(\mu_-,\mu_+)$ with $h(\mu)\ne0$. Choose $\mu$ as the length of a nonzero allowed momentum on the fixed physical torus. Let $B$ be a real spin-independent, locally parallel-transported smooth averaging row at one base point, with a nonzero flat Fourier coefficient at that momentum. A nonnegative sufficiently narrow normalized physical bump has this property; the original one-cell radial rows also have it on all sufficiently fine refinements. These tests use the original continuum Majorana source formula and leave all actual gauge fields integrated.

Use $P_+=(1+\gamma_5)/2$ and the time Clifford matrix $\gamma_0$ in the fixed Euclidean source frames. The positive- and negative-chirality physical rows for this subtraction are
$$
 A=P_+B h(|\not D|),\qquad \gamma_0 A S,\qquad
 |\not D|=(-\not D^2)^{1/2},\quad S=\not D/|\not D|.
$$
Set $S=0$ on the kernel; it occurs only with the test $h$. Both are legitimate smoothed linear tests of the original gluino. The second acts only on the negative input because $S$ anticommutes with $\gamma_5$. It transforms covariantly, and so does the fixed root color trace below. The two rows need not have the same shape. Charge transposition gives the needed usual Hilbert adjoint on these rows: $S^T C=CS$, $S^\dagger=-S$, $\gamma_0^T C=-C\gamma_0$, $\gamma_0^\dagger=\gamma_0$, and the real row and its even spectral filter intertwine charge transposition with their adjoints. The two minus signs therefore agree on the composed negative row.

**Uniform physical tails.** On the selfadjoint operator $i\not D$ the two spectral multipliers $h(|\not D|)$ and $h(|\not D|)S$ are smooth compactly supported functions of the real spectral parameter, since the support is disjoint from zero. For two sets at distance $d$, the norm of their off-diagonal block for a multiplier $\phi(i\not D)$ is at most $(2\pi)^{-1}\int_{|t|\ge d}|\widehat\phi(t)|\,dt$. This follows by Fourier inversion and propagation speed one of the unitary Dirac wave group (the principal symbol is Clifford multiplication, and the metric connection preserves the local energy). Therefore these physical source rows have tails bounded by $C_n(1+\mu d)^{-n}$ at every $n$, uniformly in the gauge connection, mesh and volume for fixed scaled filter. Truncating the time Fourier integral also approximates the row by an operation depending only on the connection within the corresponding physical distance of the support of $B$. This uses the same domain of dependence and the local gauge construction of the initial transported row.

**The actual amputated quadratic coefficient.** Write $\langle\cdot\rangle_m$ for the original positive oriented native vacuum measure. Identify the negative output row space with the positive one by $\gamma_0$ after forming the ordinary charge-stripped covariance. Define
$$
 X=\left\langle A(m^2+|\not D|^2)^{-1}A^\dagger\right\rangle_m,\qquad
 Y=\left\langle A|\not D|(m^2+|\not D|^2)^{-1}A^\dagger\right\rangle_m .
$$
Only frequencies in the specified shell occur. In particular $\mu_-X\le Y\le\mu_+X$. For nonzero $m$ the exact fine contraction is $(m-\not D)/(m^2+|\not D|^2)$. Multiplying by the two row maps and using $S^\dagger=-S$, $S^2=-I$ on the shell, gives the full **integrated connected** two-point matrix
$$
    \begin{pmatrix}mX&-Y\\Y&mX\end{pmatrix}.
$$
The one-point function vanishes by fermion parity. At zero mass the same expression follows by the original bordered coefficients: the spectral rows annihilate every zero mode, so no vacuum-zero configuration contributes to this two-source contraction, and the contracted propagator is bounded on the shell.

The form $X$ is strictly positive at all these masses on every fixed compatible finite cutoff of the unconditioned theory. At identity links the allowed plane wave with $|p|=\mu$ and the stated overlap of $B$ gives a positive contribution in every positive-chirality spin-color row. At zero mass the flat vacuum weight vanishes, but [arbitrarily small periodic noncommuting link perturbations](../../../../gauge_spacing.md) lift its entire twelve-dimensional kernel while keeping admissibility. The shell overlap remains strictly positive on a sufficiently small neighborhood by the continuous functional calculus of the smooth compact multiplier (or by its wave integral). Each such neighborhood with invertible Dirac and positive native weight has positive full Haar measure. This proves strict positivity also in the averaged $X$ at $m=0$. The same argument works on the three-to-one identity coarse-link fiber with the explicitly constructed hidden perturbations in §3 of that reference. No uniform lower bound on the whole shell weight is needed.

Since $Y>0$, this two-point matrix is invertible even at $m=0$. In the two complex eigenspaces of the fixed chiral-block rotation its inverse is $\Gamma=(mX+iY)^{-1}$ and its Hermitian adjoint. This is the quadratic coefficient of the exact partial fermionic Legendre transform of the **logarithm of the integrated physical generating polynomial**, with the fixed charge factor stripped and the conventional source sign chosen so the free inverse is the Dirac matrix. All other desired physical sources can be retained as independent spectators. At fixed cutoff the Berezin inverse-function construction solves for the transformed sources order by order because the body of the linear source-to-field map, the two-point matrix, is invertible. Its higher coefficients retain all connected spectator contractions and topological source sectors. At $m=0$ the entire transform obeys the original simultaneous axial rule on the new fields and spectators by equivariance of the two rows and of the Legendre pairing.

The precise scalar/kinetic subtraction at frequency $\mu$ is
$$
 m_{\rm sub}=\mu\,\frac{\operatorname{tr}\operatorname{Re}\Gamma}
                         {\operatorname{tr}(-\operatorname{Im}\Gamma)} .
$$
The traces are on the positive-chirality root spin-color row space. Even when $X,Y$ do not commute, $\operatorname{Re}\Gamma=m\Gamma^\dagger X\Gamma$ and $-\operatorname{Im}\Gamma=\Gamma^\dagger Y\Gamma$. Consequently
$$
 m_{\rm sub}(0)=0,\qquad
 \frac{\mu}{\mu_+}\ \le\ \frac{m_{\rm sub}(m)}m
                     \ \le\ \frac{\mu}{\mu_-}\qquad(m\ne0).
$$
The constants apply throughout refinement at fixed physical shell and period. They give the same bounds for the derivative at zero at every finite cutoff, by analyticity of the original massive source and inversion at the nonsingular matrix. Narrower shells give arbitrarily close multiplicative tracking when an allowed frequency remains in their interior. This is an actual gauge-invariant off-shell mass condition at nonzero physical frequency with a unique zero and quasilocal tests. It selects the scalar of this complete partial Legendre functional. The partly deconvolved all-site action has a [positive interacting constant-mode quadratic scalar at the same zero mass](local_schur_mass_review.md); identifying the shell subtraction with a common uniformly local all-site renormalized mass requires its own matching estimate.
