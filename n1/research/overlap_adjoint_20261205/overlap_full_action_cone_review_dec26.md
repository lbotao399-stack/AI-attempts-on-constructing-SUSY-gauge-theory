# Scientific review of the spectral cone and closed charges on completed products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09,
D12, F03, F04, F05, F06, F08, F09 and F10. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI
reviewer. I previously reviewed Selection, Return, Fields,
Averaging, Contacts and Outer.

**ACCEPT [Cone §§1–4](overlap_full_action_cone_dec26.md)**
at **bcb145815c642316efb7af87b585df84a3adaf51** under its
stated hypotheses. I matched all eleven references to disk
and **037a2c5a7d8b9860bb3d4117a50a969c13a477f6**.
Seven also match main
**82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.
The four additional inputs are
[Selection](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**,
[Outer](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**,
[Ward](overlap_full_action_ward_dec26.md)
**607f2d52319db1f4cb2e03dc23d88e2f89852852** and
[Orders](overlap_full_action_orders_dec26.md)
**5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The separation of
distinct sites there leaves internal coincidences
dependent on the adjoint hypotheses of Outer and Ward.

## 1. Conjugation and the common domain

Use the selected massless adjoint theory with $e=0$
and one vacuum denominator. A real upper plateau and
its reflection have derivatives separated from both
half-words. In the lower term, reversal moves the odd
current through the parity of $E$. The upper term
acquires exactly this sign on moving past $\Theta E$.
As in [Forward cone (6), (23)](overlap_forward_cone_dec26.md)
**d62c681a43badce702f3eccd0bf1cf00f0b3b70a**,
$\Theta^2=1$ puts the matrix $\mathsf S$ **inside**
the antilinear reflection. Thus the conjugate-linear
first slot already conjugates its entries. This gives
the coefficient $-\mathsf S_{\alpha\dot\beta}$ in
$Q_\alpha^{0\dagger}$. Pairing an image of a null
input with itself proves descent on finite sums.
Compact positive supports allow a fresh enclosing
profile after every finite sequence of operations.

Translations differentiate the test with a minus
sign. Their generators therefore give $H$ and
$\mathrm i P_k$ on the positive test derivatives.
Ward (4) on reflected pairs gives the mixed bracket
with the barred row as
$$
   -a\left(t^4 H+
       \mathrm i\sum_{\substack{k=1,2,3\\\mathrm{spatial\ metric}}}
                            t^k P_k\right).
$$
The adjoint row multiplies this on the right by
$-\mathsf S^T$.
[Charges (5) and Theorem 1](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2**
give $t^4\mathsf S^T=1$, the Hermitian matrices
$\sigma_k=\mathrm i t^k\mathsf S^T$ and $a>0$.
For coefficients $\xi_\alpha$ the adjoint combination
uses $\bar\xi_\alpha$. The vector in (3) is the
Pauli expectation in $\bar\xi$. Every unit direction
occurs since the matrix
$(1+\mathbf n\cdot\boldsymbol\sigma)/2$ is a rank-one
orthogonal projection for each such $\mathbf n$.

## 2. Spectral localization

The joint spectral measure $\mu$ for a core vector
has finite energy and momentum first moments by
Outer §1. In particular the measure
$d\lambda=(1+E'+|\mathbf p|)d\mu$ is finite before
using the cone. For $h$ orthogonal to the span of
§2, $\bar h\,d\lambda$ has finite variation by
Cauchy–Schwarz. Fourier uniqueness at fixed integer
$l\ge0$ gives for every momentum Borel set $B$
$$
   \int_{\mathbf p\in B} e^{-l E'}\bar h\,d\lambda=0 .
$$
Push forward on this set by $E'\mapsto e^{-E'}$.
The moments include the constant. Polynomial density
on $[0,1]$ gives the zero measure, including at the
endpoint corresponding to zero energy. The inverse
on $(0,1]$ is measurable. Rectangles therefore give
$h=0$ almost everywhere.

Every vector associated to a finite combination of
these multipliers still belongs to $\mathcal D_0$.
The signed form in (3) is continuous since
$$
 \left|\int(E'+\mathbf n\cdot\mathbf p)
                   (|g|^2-|h|^2)\,d\mu\right|
 \le \|g-h\|_{L^2(\lambda)}
       \big(\|g\|_{L^2(\lambda)}+\|h\|_{L^2(\lambda)}\big).
$$
The indicator of the strictly negative set is an
allowed limit. A countable dense set of directions
then excludes $E'<|\mathbf p|$ for every core
vector. The same spectral projection annihilates
the completion. No cone on the complement of the
separated space was needed for the proof.

## 3. Closed operators

For each $s>0$ the boundedness of $H^s e^{-tH}$ at
fixed $t>0$ and heat invariance make $\mathcal D_0$
a core for $H^s$. Formula (5) extends to
$D(H^{1/2})$ as a form by (4). For
$\psi\in D(Q_\alpha^*)$ and $\phi\in\mathcal D_0$,
$$
  \langle Q_\alpha^0\phi,e^{-tH}\psi\rangle
     =\langle Q_\alpha^0 e^{-tH}\phi,\psi\rangle
     =\langle\phi,e^{-tH}Q_\alpha^*\psi\rangle .
$$
Thus the heat-regularized adjoint graph lies in the
graph of the closure of $Q_\alpha^{0\dagger}$. Passing
to $t=0$ proves equality. The same argument applies to
the two symmetric combinations since each is bounded
on the core by a constant times $\|H^{1/2}\psi\|$.

The closed graphs are invariant under simultaneous
heat on both entries and hence reduce that bounded
self-adjoint operator. Its spectral projections give
those of $H$ since the heat multiplier is injective
on finite energies. Spatial shifts act in both
directions. On bounded energy intervals (5) gives
$$
  \|H^s Q_\alpha\psi\|
       \le\sqrt{2a}\,\|H^{s+1/2}\psi\| .
$$
Taking increasing intervals and using closedness gives
the same inequality on $D(H^{s+1/2})$, also for the
adjoints. Two rows thus cost at most $2a\|H\psi\|$.
The algebra extends by the $H$ core. Taking its spin
trace after heat regularization identifies the joint
kernel with $\ker H$, which equals the translation
invariants by (4).

On the separated subspace,
[Symmetry Theorem 4](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**
identifies the shell action for the row and adjoint.
The old heat-invariant core is a graph core for both
by smoothing. For $\psi\in D(Q_\alpha)$ and an old
adjoint vector $\phi$,
$$
 \langle Q_{\alpha,\mathrm{old}}^*\phi,P_{e_4}\psi\rangle
     =\langle\phi,P_{e_4}Q_\alpha\psi\rangle .
$$
Closedness of the old row gives the projected domain
and image. Exchanging row and adjoint gives reduction.

## 4. Slab and checks

The reflected slab word $E'=\Theta(T_{-\tau e_4}E)$
is in the same open slab. Reversing $E'T_{\tau e_4}G$
gives $(T_{-\tau e_4}\Theta G)(T_{-\tau e_4}E)$ in
that order, with no further interchange. This proves
the dense adjoint inclusion and descent. The charge
on the translated upper word crosses $E$ once,
giving $(-1)^{|E|}$ in (6). The upper word and the
reflected test have positive distance from the
slab profile. Ward (1) therefore gives the whole
right side, including numerical slots.

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. The repository checks
for [Forward cone](check_overlap_forward_cone_dec26.py),
[Charges](check_overlap_physical_charges_dec25.py),
[Common charges](check_overlap_common_charges_cross_family_review_dec26.py)
and [Symmetry](check_overlap_schedule_symmetry_dec26.py)
passed. Independent two-mode matrix models covered
80 component pairs and 80 spinor norms. Changing the
mixed sign changed 71 values and reversing spinor
conjugation changed 34. I checked 64 slab adjoints,
128 graded commutators and 63 finite graph projection
relations. Heat interpolation at four energies and
Fourier characters on four momenta per axis isolated
all 256 atoms, including the 63 nonzero momenta at
zero energy.

These are finite tests. The domain conclusions use
the analytic argument above. The result concerns
completed Euclidean polynomial products in the
selected limits. It does not prove sharp-time field
operators, vacuum uniqueness or a strictly positive
spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
