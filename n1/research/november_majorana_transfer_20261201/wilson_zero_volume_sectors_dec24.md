# Selecting a positive-energy Wilson vacuum with joint clustering in mean

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B09, D07.2–D12 and F10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [vacuum (1)–(2)](wilson_zero_volume_vacuum_dec24.md)
and [transfer (1)–(6)](wilson_zero_volume_transfer_dec24.md)
through **3f6e3caf3d33e22c0c1f4099b9e64cc01c2b7090**.
All limits in this note are at fixed spacing.

## 1. Component states and the time generator

Realize the functions $h_X$ of vacuum §2 on the countable
product of compact coordinate disks with their joint
probability law $\nu$. Denote a point there by $\omega$.
On a common full measure set the rule
$$
                           X\longmapsto h_X(\omega)                 \tag{1}
$$
defines a positive normalized state of $\mathcal A$.
Indeed choose representatives on a countable dense rational
complex star algebra, closed under spatial translation and
parity and including $V_\infty$ and the chosen original
words. Impose linearity over this scalar field, the norm
bound, adjoint rule, positivity on every $X^\dagger X$ and
the value on one. Each condition holds almost everywhere by
the compression. Extend by continuity. The integral of (1)
against $\nu$ is the original vacuum state by (2) of vacuum.

Use the Hilbert space completion of this algebra modulo the
null vectors with inner product $h_{X^\dagger Y}(\omega)$,
and left multiplication, denoting its unit vector by
$\Omega_\omega$ and its transfer by $V_\omega$. Positivity
and the operator order in $\mathcal A$ give the original
operator norm bounds. Since $P V_\infty=P$,
$V_\omega\Omega_\omega=\Omega_\omega$. Spatial translations
are represented by commuting unitaries $U_\omega(z)$
fixing this vector and commuting with $V_\omega$, since
$P U(z)=P$ and the spatial translates have the same
compressed functions. Parity is likewise unitarily
represented and fixes the vector, since $P$ has even range
by transfer (6). These identities use only countably many
conditions before extension. Thus $0\le V_\omega\le1$.

The transfer is injective for almost every component.
For each $X$ of the dense algebra,
$$
 \int\|(1-V_\omega)^k X\Omega_\omega\|^2\,d\nu(\omega)
             = \|(1-V_\infty)^k X\Omega\|^2
                       \longrightarrow0 .
$$
The integrand decreases to the squared norm of the projection
on the zero eigenspace. Use the countable set and density.
For odd $X$, with $b=c(m+1/\beta)$ in transfer (6), the
operator $X^\dagger(e^{-b}-V_\infty)X$ is nonnegative on
the range of $P$, since $X$ maps that range into odd parity.
Compression and density on the odd vectors give
$$
 \boxed{\displaystyle
      H_\omega=-a_t^{-1}\log V_\omega\ge0,\qquad
      H_\omega|_{\rm odd}\ge b/a_t,\qquad H_\omega\Omega_\omega=0 .} \tag{2}
$$
The log has its spectral domain as in transfer §3.
The odd invariant slice unitary of odd §2 creates a vector
of norm one in each component. The spatially invariant
subspace is not assumed to have dimension one.
Real-time translation is the strongly continuous unitary
group $\exp(-\mathrm i t H_\omega)$ by bounded convergence
of the spectral multipliers on every vector.

## 2. The joint invariant vector and cluster statement

For $X,Y$ from the chosen original words take the following
Cesàro mean, with the translation of a slice word denoted
by $\tau_z X$ in space:
$$
 \frac1{L(2L+1)^3}
  \sum_{\substack{|z|_\infty\le L,\ L\le n<2L\\
                   \text{space and time translations}}}
             h_{Y^\dagger V_\infty^n(\tau_z X)} .
$$
By vacuum (1) this differs in $L^2(\nu)$ by a vanishing
quantity from the conditional expectation on $\mathcal I$
of the product of the reversed reading and the translation
average of $g_X$. In the physical word the shift in time
is $n$ up to a fixed displacement of supports, which leaves
the mean ergodic limit unchanged. The conditional expectation
therefore tends in $L^2$ to $\overline{h_Y}h_X$.
On the other hand the displayed averages converge pointwise
on the set of §1 to the matrix elements between $Y\Omega_\omega$
and $X\Omega_\omega$ of the joint invariant projection by
the same strong mean ergodic argument as in vacuum §2.
Uniqueness of the limit in probability and countable density
give, for almost every component,
$$
 \boxed{\displaystyle
       \mathbf1_{\{0\}}(H_\omega)
         \prod_{j\ {\rm spatial\ axes}}
              \mathbf1_{\{1\}}(U_\omega(e_j))
           = |\Omega_\omega\rangle\langle\Omega_\omega| .}           \tag{3}
$$
Here $e_j$ is a spatial unit displacement. All projections
in the product commute. The vacuum is cyclic for bounded
slice operations and integer forward propagation by construction.
It is also cyclic using the slice operations translated by
real times. Indeed the cyclic closed space of the latter
operations is invariant under the time group and its adjoint
since the vacuum is fixed. It reduces the group and thus
contains the results of applying its bounded spectral
functions, including $V_\omega$, to its vectors.

For any bounded operators $A,B$ in the component, average
$\langle\Omega_\omega,A\, U_\omega(z)e^{-\mathrm i tH_\omega}
 B\Omega_\omega\rangle$ over spatial cubes $|z|_\infty\le L$
and $0\le t\le T$ with normalized counting and Lebesgue
measures. As both lengths tend to infinity independently
the average tends to the product of the two vacuum readings
by (3), because the time multiplier tends boundedly to
$\mathbf1_{\{0\}}(H_\omega)$. This is joint clustering in
mean. It implies neither unaveraged spatial clustering nor
a gap on the orthogonal complement of the vacuum.

## 3. Source selection in the actual finite measure

Fix a point in the full set above, also in the support of
the joint coordinates. Take the first $k$ elements of the
chosen dense list. There is a positive measure event on
which their values differ from the selected values by at
most $1/k$. For this assertion include all these coordinates
in the countable product, using their joint law. By vacuum
(2) the normalized indicator of the event in $L^2(\nu)$
is a joint invariant unit vector whose expectation on those
elements has error at most $1/k$. Approximate this vector by
a finite sum of $P Z\Omega$ with $Z$ original words. In turn
approximate each projection by the finite spacetime means
of vacuum §2. These use words at times going to infinity.
The approximation in norm can be made smaller than
$1/(10k(1+\max_i\|X_i\|))$, where the maximum is over the
first $k$ elements. Renormalizing a vector within $\delta<1/2$
of a unit vector changes it from the original unit vector
by at most $2\delta$. Its expectation of a bounded operator
then has error at most $4\delta$ times the norm.

Approximate the fixed middle operators by finite sums of
original ordered images in operator norm to error $1/k$
before the last finite-volume passage, choosing the exterior
time gaps longer than their support. For each $k$ the resulting
matrix elements and the norm square of the approximating
vector use just finitely many ordered words, the latter
norm square tending to a strictly positive value.
Use transfer (1) on the original subsequence, taking $N$
large enough that the normalized matrix elements have
additional error at most $1/k$ and neither end meets the
thermal seam. This produces one increasing diagonal sequence
of normalized reflected insertions in the original thermal
integrals realizing the component on the dense list.
For the original words themselves use those words at the
middle without approximation. The construction uses actual
Grassmann sources on the two remote sides and retains the
coherent convention at each time. It does not change any
bulk parameter. It supplies no supersymmetric vacuum or
continuum charge limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
