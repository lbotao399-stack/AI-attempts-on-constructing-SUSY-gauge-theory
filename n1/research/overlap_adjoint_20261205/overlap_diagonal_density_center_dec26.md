# The same central algebra for the completed Euclidean insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Local (1)–(4) and corollary](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Norm (1)–(7)](overlap_diagonal_density_norm_dec26.md)
  **9aa07406d81c0526053dc4e3a9777ad3fe560c8b**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors §1, (1a), (2)–(6), Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.

## 1. Approximation in operator norm on a cell

Use Slab with its hypotheses, selection of periods
and one vacuum denominator on the massless adjoint
Majorana overlap, four antiperiodic spin directions,
periodic SU(2) links and trivial center background.
Use all saturated terms. The completed polynomial
products are those of Local, with the extension to
the covariant presentation of Covariance (5).

Take the cell of Slab §3, with time interval
$(0,\ell)$, $\ell=3^i/2$. Let $T$ and $W_j$ obey
Local §1, with the closure of the neighborhood
$\mathcal U$ and all exterior supports in the cell.
Then, with $E$ of the same kind as in Local (1),
one may achieve
$$
       \max_j\|\mathbf O((T-E)W_j,\ell)\|<\epsilon
                                                                    \tag{1}
$$
in **operator** norm.

Indeed use Slab (2) in the tensor approximation of
Local §2. For each exterior test the joint product
of this test with the error of the tensor
approximation tends to zero in every fixed test
seminorm. Use the induction in Local §§2–3, now
with this one fixed cell throughout. For disconnected
tuples one can place the smaller neighborhoods
strictly inside the original one. The successive
applications of induction treat all previously
chosen terms and all other fixed factors as
exterior, with the stated support margins. There
is no multiplication of separately approximated
operators in the same slab. For the connected tuples
of (2) there use Slab (5) in place of Norm (2).
The initial geometry is translated to the grid
before choosing any tunings, and the root count and
rescaling of Local (4) still give $C M^{-1/2}$,
$M=a_0/a_q$ at interior level $q$. All constants
required for this last bound refer to the fixed
exteriors at that step of induction. At fixed $q$
each remaining term is again shorter or disconnected
with the stipulated margins. This proves (1) with
the original signs and coefficient choices. In
particular for $W_1=1$ every completed insertion in
this cell is a norm limit of sums of separated ones.

## 2. Commutation with the diagonal operators

By Local and Sectors Theorems 2–3 use
$\mathcal Z$ for the abelian algebra on $\mathcal H$
which is diagonal in the central decomposition of
the real-time fields. It commutes with the heat
operators. We claim that every bounded slab
insertion commutes with $\mathcal Z$,
$$
         Z\mathbf O(E,\tau)=\mathbf O(E,\tau)Z
              \qquad(Z\in\mathcal Z,\ \tau>0).
                                                                    \tag{2}
$$

First consider one centered polynomial field $V$
on a compact test $f$ in the open slab. On
separated inputs Slab agrees with Sectors (1a),
by Operators (2) or its joint test extension.
Both operators are bounded and such inputs are
dense by Local. The sharp-time form
$\varphi_V(g)$ for a spatial test $g$ commutes
in pairings with $Z$ on
$\mathcal D_\infty=\bigcap_{k\ge1}D(H^k)$.
In fact Sectors Theorem 2(b) gives the identity
after real-time smearing, and the unsmeared
pairings are continuous in real time by Operators
(3) and strong continuity of time translations in
each graph norm. Smear with a smooth delta sequence
at zero. The identity follows since $Z,Z^*$ commute
with $H$ and preserve all these domains.
Now integrate the heat-sandwiched form of Sectors
(1a) with the support margin. The bound Operators
(1) proves (2) for that field. A scalar adds a
multiple of $e^{-\tau H}$.

For separated words in strictly ordered time
intervals compose single-field insertions, using
heat for empty intervals. Positive energy §4
gives exactly this composition on the completed
core. A reordering contributes its usual graded
sign. For separated compact supports with possible
overlap of their time projections, consider first
a tensor test and let $A=\mathbf O(E,\tau)$.
There are finite sums $A_l$ of strictly ordered
insertions with
$$
           A_l[F]\longrightarrow A[F],\qquad
           A_l^*[G]\longrightarrow A^*[G]                         \tag{3}
$$
for **separated** inputs $F,G$. To see this,
partition the time coordinates smoothly into
intervals of length at most $1/l$ with nonnegative
functions adding to one. Discard tuples whose
closed intervals meet one another. The discarded
product weight lies between zero and one and is
supported within $2/l$ of an equal-time set.
All spatial and time positions of the fields in
a given word remain pairwise separated by the
original positive distances in four-space. After
including the shifted input they still lie on a
compact set of distinct positive points. Operators
Lemma 2(c) gives a bounded continuous vector on
this set. The integral of its norm against the
discarded tests tends to zero by dominated
convergence. The formal adjoint uses the reflected
and reversed tests of the same partition, so the
second convergence holds too. For an uncentered
field expand off its mean, a constant times
integration of the test by translation invariance.
Keep the integrated coordinates in this argument
even when the corresponding field is scalar.

Thus for separated inputs,
$$
  \langle[G],ZA[F]\rangle
    =\lim_l\langle A_l^*[G],Z[F]\rangle
    =\langle[G],AZ[F]\rangle .
$$
This only uses (3) on the dense inputs. No bound
uniform in the derivatives of the time partitions
was assumed. Density and Slab (2) extend the
identity. Smooth joint tests away from all
diagonals follow by a finite partition and tensor
approximation on separated boxes.

Now take arbitrary completed $E$ on a compact
test in $(0,\tau)$. For an allowed $\ell>\tau$
large enough for its spatial supports, (1) with
the identity exterior gives (2) at width $\ell$.
By Slab §2,
$$
       \mathbf O(E,\ell)=
             \mathbf O(E,\tau)e^{-(\ell-\tau)H}.
$$
Commute $Z$ through the heat factor. Its range
is dense by the spectral calculus, and the
operator at $\tau$ is bounded. This proves (2)
for every width, without asserting (1) for
arbitrarily thin slabs.

## 3. Reverse inclusion

Let $\mathcal B$ be the von Neumann algebra generated
by all these bounded Euclidean slab operators, with
the empty products included. This is a global algebra.
The preceding result gives $\mathcal Z\subseteq\mathcal B'$.
In fact
$$
              \mathcal B'=\mathcal Z,\qquad
              \mathcal B=\mathcal Z',\qquad
              \mathcal B\cap\mathcal B'=\mathcal Z .                \tag{4}
$$

Take $X\in\mathcal B'$. The empty products imply that
$X$ commutes with the spectral calculus of $H$ and
preserves every energy domain. For compact smooth
spatial $g$ use a single centered label $V$ on
$f=\chi\otimes g$ in Sectors (1a). Commuting $X$
and using arbitrary smooth time tests $\chi$ in
$(0,\tau)$ gives
$$
         X e^{-tH}\varphi_V(g)e^{-(\tau-t)H}
           =e^{-tH}\varphi_V(g)e^{-(\tau-t)H}X
                       \qquad (0<t<\tau).
$$
The operator family is norm continuous in the
interior by leaving fixed positive heat intervals
next to the form, using Operators (1).
Set $t=\tau/2$ and take $\tau\downarrow0$ in
pairings on $\mathcal D_\infty$. Operators (3)
gives the form commutation there, since the heat
converges in every fixed graph norm on this
domain. Commuting real-time translations, then
integrating in Operators (4), proves
$$
          X\varphi_V(h)\psi=\varphi_V(h)X\psi
            \quad(\psi\in\mathcal D_\infty,\
                         h\in C_c^\infty(\mathbb R^4)).
$$
One can first use time-space tensors, then the
operator bound Operators (5) for general profiles.
Both factors preserve $\mathcal D_\infty$,
so this holds on the generated local algebra.
Sectors Theorem 2(c) yields $X\in\mathcal Z$.
The bicommutant theorem and commutativity of
$\mathcal Z$ give the other equalities.

By Covariance (5) the two presentations of
completed products give the same $\mathcal B$.
Indeed both changes are finite on each list,
preserve the slab and commute with exterior
multiplication across its faces. Pairing with
the core gives the operator equalities, including
the heat insertion for a scalar. In particular
(4) asserts equality of commutants for the global
algebras. It gives no identification of local
von Neumann algebras of bounded spacetime
observables or electric generators.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
