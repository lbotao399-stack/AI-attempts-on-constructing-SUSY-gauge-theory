# Kinetic relative cut for a covariant occupation projector

Use the original signed Wilson–Majorana Gauss/AP transfer on the same
lattice, in its spatial frame \(T=A^{1/2}KA^{1/2}\) (so \(A=vF_m\)).
Normalize the electric convolution \(K\) by its constant eigenvalue,
which only rescales the partition and cancels in AP expectations. At
each edge its exact spin-\(j\) eigenvalue is
\[
 k_j=I_{2j+1}(\beta)/I_1(\beta),qquad j=0,\tfrac12,1,\ldots .
\]
All spin projections below preserve Gauss, and the relative
expressions can initially be read in finite Peter–Weyl blocks. No
fieldwise Pfaffian positivity is assumed.

## Why a gauge-independent hard momentum projector does not suffice

There is a distinct obstruction before estimating the commutator.
A gauge-independent one-particle (or Nambu) orthogonal projection
\(p_{\rm hard}\) commuting with all local gauge rotations can only
have onsite blocks, each scalar on adjoint color. Indeed, for
\(x\ne y\) rotate independently at \(x\) while keeping \(y\) fixed;
every column of \(p_{{\rm hard},xy}\) must then lie in the invariant
space of the adjoint representation, which is zero. The diagonal
blocks are \(I_{\rm adj}\otimes p_x\) by Schur's lemma. Spatial
translation covariance further forces \(p_x=p_0\), so its momentum
symbol is constant. It therefore cannot be the flat hard-energy
window that distinguishes soft and hard momenta. The argument
applies to the fixed particle and conjugate modes together, since
the adjoint is real. Simply compressing an arbitrary fixed free
occupation projection by the physical Gauss projector requires
care: for orthogonal projections \(Q,\Pi\) the loss of idempotence
is
\[
 Q\Pi Q-(Q\Pi Q)^2=Q\Pi(1-Q)\Pi Q.
\]
Unless the right side vanishes, its spectrum cannot implement the
literal projection/grade argument. A gauge-dependent covariant
reference is not excluded by this observation.

## The full kinetic relative norm cannot be inferred from raw smallness

Choose one nondegenerate plaquette \(p\) and put
\(f(U)=\chi_1(U_p)\). Let \(\psi_j\) be its spin-\(j\) Wilson-loop
character, with all spectator edges constant and the Fock vacuum
outside. These are physical, orthonormal states: conditional on all
but one plaquette edge, the loop variable is Haar and the characters
are orthonormal. They satisfy \(K\psi_j=k_j^4\psi_j\), since the
character uses spin \(j\) separately on each of the four distinct
edges. Character fusion gives
\(\langle\psi_{j+1},f\psi_j\rangle=1\) for every \(j\).
Writing \(n=2j+1\), the positive Bessel recurrence implies
\(I_n/I_{n+2}\ge 4(n+1)(n+2)/\beta^2\). Consequently
\[
 \big|\langle\psi_{j+1},K^{-1/2}[K,f]K^{-1/2}\psi_j\rangle\big|
  = (k_j/k_{j+1})^2-(k_{j+1}/k_j)^2
  \longrightarrow\infty .
\]
Also \([\log K,f]\) is unbounded, by the same matrix element with
absolute value \(4\log(k_j/k_{j+1})\). This involves the original
finite-\(\beta\) Wilson kinetic operator, not a continuum heat
approximation.

The obstruction is not specific to an observable rather than a
projector. In the Gauss-invariant even onsite Fock space choose two
orthogonal singlet states independently of \(U\). On that two-state
space take the orthogonal rank-one projection
\[
 P(U)=\tfrac12
 \begin{pmatrix}1+f/4&\sqrt{1-(f/4)^2}\\
 \sqrt{1-(f/4)^2}&1-f/4\end{pmatrix}.
\]
Set it zero on the orthogonal complement. The diagonal matrix
element reproduces one eighth of the preceding unbounded commutator
on physical loop states tensored with the first singlet. This is a
Lipschitz gauge-invariant projection, not a proposed Wilson
quasiparticle split. It demonstrates why smoothness and boundedness
of a covariant multiplier alone cannot justify the full relative
kinetic commutator step. In contrast, the raw \([K,P]\) is bounded by
\(C/\sqrt\beta\) for \(\beta\ge 4\): its integral kernel is the
normalized product Wilson heat kernel times the difference of \(P\)
at the two end configurations. Schur's test and finite support give
the local angular first moment \(O(\beta^{-1/2})\) on each of four
edges. This moment bound follows from the one-link density
\(Z^{-1} e^{\beta\cos\theta}\sin^2\theta\,d\theta\),
\(1-\cos\theta\ge 2\theta^2/\pi^2\) on \([0,\pi]\),
and a normalization lower bound integrating \(0\le\theta\le
\beta^{-1/2}\). An absolute raw commutator after normalizing the top
of \(K\) does not transfer to the relative physical log norm.

## A cutoff estimate for finite Peter–Weyl multipliers

Let \(B(U)\) be any bounded Gauss-equivariant Fock multiplication
operator depending on a fixed set \(S\) of links, whose Peter–Weyl
degree per edge is at most adjoint and only integer spins occur.
The spectator spins are then unchanged, and a block on the edges
in \(S\) can only have shift \(d_e\in\{-1,0,1\}\) at each edge,
by tensor-product fusion. Let \(E_J\) be the joint cutoff
\(j_e\le J\) on those edges only. On low source and target blocks
the sharp relative comparison factor of a kinetic commutator is
\[
 \left|\sqrt{k(\mathbf j')/k(\mathbf j)}-
           \sqrt{k(\mathbf j)/k(\mathbf j')}\right|,
 \qquad k(\mathbf j)=\prod_{e\in S}k_{j_e}.
\]
Strictly no spectator inverse is needed: the spectator eigenvalue
cancels on each spectator block. For \(n=2j+1\), using the recurrence
and order monotonicity \(I_{n+1}\le I_n\) at positive argument gives
\[
 1\le I_n/I_{n+2}\le
 1+2(n+1)/\beta+4(n+1)(n+2)/\beta^2 .
\]
For completeness, \(I_{n+1}/I_n\) is the expectation of \(t\)
under the density proportional to
\(e^{\beta t}(1-t^2)^{n-1/2}\,dt\) on \([-1,1]\), by the integral
representation and integration by parts; it is strictly between
zero and one. The displayed upper bound then follows by applying
the recurrence to \(I_{n+1}/I_{n+2}\) once more.

Let \(q=1+2(2J+2)/\beta+4(2J+2)(2J+3)/\beta^2\) and \(s=|S|\).
For any shift \(\mathbf d\), the associated block operator is a
direct sum of orthogonal partial input–output blocks, and its norm
is at most \(\|B\|\). Summing the at most \(3^s\) shifts thus gives
\[
 \|E_J K^{-1/2}[K,B]K^{-1/2}E_J\|
 \le 3^s\bigl(q^{s/2}-q^{-s/2}\bigr)\|B\|.
\]
This is \(O_s(\(J+1\)/\beta)\|B\|\) when \(J+1\le\beta\).
The proof also gives the same bound with \(J+1\) replacing \(J\)
for the entire low–high crossing \(E_J\leftrightarrow1-E_J\),
because every shifted block that crosses has every changed
edge's spin at most \(J+1\). This last observation supplies no
bound on the high–high part. For a smooth banded occupation
projector one has to verify its actual Fock multiplication degree,
not that of its one-particle input: taking a many-particle
occupation projector can increase the degree. The same proof
allows any fixed degree with its corresponding band width and
constants.

In the full spatial transfer, \([P,T]\) contains the above kinetic
defect sandwiched by \(A^{1/2}\), **and** both commutators with the
outer multipliers:
\[
 [P,T]=[P,A^{1/2}]KA^{1/2}
 +A^{1/2}[P,K]A^{1/2}+A^{1/2}K[P,A^{1/2}].
\]
A physical low-\(-\log T\) window is not a low-\(j\) cutoff of
\(K\). The remaining estimates are (i) a control of high electric
spins in the actual multiplier-weighted external amplitudes, not
in an independent kinetic state; (ii) the two multiplier
commutators or their exact cancellation for a chosen occupation
basis; (iii) the scalar and current grade conditions and
normalization in QUANTITATIVE_HARD_OCCUPATION_INTERFACE. In
particular this does not exclude a physical occupation suppression
using some other cutoff, or change a Ward determinant or score.
