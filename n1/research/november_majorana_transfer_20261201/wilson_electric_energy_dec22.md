# The energy of a transported electric insertion near a thermal eigenvalue

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D01–D03. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target and input](wilson_electric_time_target_dec22.md).

## 1. Physical trace and the ratio estimates

Use the [thermal rectangle §§1–3](wilson_holonomy_rectangles_dec20.md),
blob **72fabff876162d91df5ca9744b0b677321e1c78e**, at side and
period $N$ with $h=1/\beta=g^2/4$, $\beta/\log N$ in a compact
positive interval and $|m|\le1/2592$. Keep all periodic gauge
links, periodic spatial spin, antiperiodic time, the original
negative Majorana exponent, charge divisor and signed thermal
partition $Z_1$. We assume exactly its spin comparison (2),
$$
                \log(Z_2/Z_1)=o(Nh),                               \tag{1}
$$
where $Z_2$ changes only one spatial spin to antiperiodic.
In particular at $\beta=4\log N$ this holds uniformly outside
[the open mass interval (2)](wilson_orbit_window_dec22.md),
blob **c091996901e9760cfd0c1d77ab36bff1b28ce1dc**. Inside that
interval the implication below retains (1).

Use the spatially centered transfer $T'=B^{1/2}KB^{1/2}$,
with $B$ the magnetic weight times the full Fock density and
$K$ the kinetic convolution. Denote its restriction to neutral
singlets by $\Lambda$, to singlets with one adjoint at $o$
by $T_o$, and with one fundamental and its dual at adjacent
sites $x,y$ by $T_{xy}$. A static index tensors the transfer
by identity before taking singlets. Use the common spin on all
these spaces. Write $\tau=Z_1^{1/N}$. Then
$$
 \begin{aligned}
 \operatorname{Tr}\Lambda^N&=Z_1,\qquad
               \operatorname{Tr}(T')^N\le2Z_1,\\
 \operatorname{Tr}T_o^N&\le Z_1 e^{-\gamma Nh},\qquad
 \operatorname{Tr}T_{xy}^N\le Z_1 e^{-(1/2-o(1))Nh}                 \tag{2}
 \end{aligned}
$$
for some $\gamma>0$. The second trace is unrestricted. Indeed it
is the multiplicity sum with dimension weights, so
[one-sign reflection (1)](wilson_holonomy_reflection_dec20.md),
blob **c495b304e6ca1cfbb85d00cd29ba7741c63edf5e**, gives the
first line and the adjoint inequality. For the neighboring pair
use thermal rectangle (1), with $2C_1 R(x,y)=2(3/4)/3=1/2$
at the singlet minimum. This last constant is essential.

For any output transfer $T_S$ above (also with a fixed extra
identity tensor), write $\mu_i$ for its eigenvalues, $\lambda_j$
for the neutral ones and $r=\mu_i/\lambda_j$ for the entry
ratio. Work on the positive eigenvalues. The kinetic convolution
has strictly positive eigenvalues and $B$ has positive lower
bound at each fixed finite lattice. On columns $M$ out of the
neutral space use
$$
 \mathcal R_S M=T_S M\Lambda^{-1},\qquad
 \langle L,M\rangle_w=
    \sum_{\substack{i,j\\{\rm output,\ input\ eigenstates}}}
             w_j\overline{L_{ij}}M_{ij},\qquad w_j=\lambda_j^N/Z_1 .
$$
Here $\mathcal R_S$ is just multiplication by $r$. A negative
power on the right specifies columns on input eigenvectors.
All norm claims will use the displayed weights. Let $s$ be a
fixed positive integer. The following condition uses Schatten
norms on ordinary operators, for some fixed $p,C$:
$$
              \|M\Lambda^s\|_{N/s}\le C h^{-p}\tau^s.              \tag{3}
$$
Bounded left multiplications preserve (3), with the corresponding
cost. Appending $T_{S'}$ on the left after such a multiplication
and $\Lambda^{-1}$ on the right increases $s$ by one by (2)
and Hölder. Increasing $s$ alone is also allowed.

For $0\le l\le N-2s$ real we have
$$
 \sum_{\substack{i,j\\{\rm eigenstates}}} w_j r^l |M_{ij}|^2
   = Z_1^{-1}\|T_S^{l/2}M\Lambda^{(N-l)/2}\|_2^2
   \le C^2 h^{-2p}
            (\operatorname{Tr}T_S^N/Z_1)^{l/N}.                   \tag{4}
$$
This is Hölder with reciprocal exponents $l/(2N),s/N$ and
$(N-l-2s)/(2N)$. In particular if the trace ratio is at most
$C_1 e^{-bNh}$ for $b\ge0$, then for fixed $a<b$ the part
at $r>1-ah$ in every moment $0\le l\le N/2$ is exponentially
small in $Nh$. For $a\ge0$ use the moment $N-2s$ and multiply
by $(1-ah)^{l-N+2s}$, and for $a<0$ use the same inequality
with $l-N+2s\le-N/2+2s$. For the full transfer take $b=0$.
All polynomial factors in $h^{-1}$ are absorbed. The same
conclusion holds for the integral of $(r-1+ah)_+$ by using
moments zero and one. None of these tail arguments imposes a
pointwise bound on a transfer ratio.

We shall also apply smooth scalar functions $f(r)$ to entries
of $M$. For smooth compactly supported $u\mapsto f(e^u)$, (3)
continues to hold with the additional factor given by the
integral of the absolute Fourier transform in Fourier inversion
units. Indeed each mode acts on $M\Lambda^s$ by left and right
unitary imaginary powers. The integral is bounded by a constant
times the sum of the ordinary $L^1(\mathbb R,du)$ norms
of this function and its second derivative by two integrations
by parts. Thus supports in a fixed compact subinterval of
$(0,\infty)$ and derivative costs polynomial in $1/h$ suffice.

## 2. Lifting an adjoint through a spatial path

Use the frame of [the original Wilson clover](../stage30_20261124/wilson/ward/current_and_ward.md).
Represent a fundamental matrix by $q_0 1-{\rm i}\boldsymbol q\cdot
\boldsymbol\sigma$, with Pauli matrices $\boldsymbol\sigma$ and
real quaternion coordinates. Real quaternion coordinates use
the Euclidean metric, extended to the Hermitian metric on
complex coefficients, so the matrix inner product is
$\operatorname{tr}(A^\dagger B)/2$. This identifies the two
fundamental slots with a four-dimensional Hilbert space in which
a link matrix has norm one.

Let $e$ be the oriented spatial bond from $x$ to $y$, and
$O(U)$ the adjoint transport from $o$ to $x$ in the spatial
configuration $U$ along any fixed path. Use multiplication
columns $P$ and $J$ into the pair sector, from the neutral
and $o$ sectors respectively:
$$
 P(U)=U_e,\qquad J(U)v=-{\rm i}\big((O(U)v)\cdot
                         \boldsymbol\sigma\big) U_e .
$$
They are equivariant isometries with $J^\dagger P=0$. Indeed
a rotation at $x$ conjugates the Pauli matrix and multiplies
$U_e$ on the left, and the rotation at $y$ multiplies on
the right by its inverse. In particular for spatial arguments
$U,V$ we have
$$
                  J(U)^\dagger P(V)=O(U)^T\boldsymbol q(V_e U_e^{-1}).
                                                                        \tag{5}
$$
The product here is the positive-time face based on the $U$
slice when $V$ follows $U$, in temporal gauge. Reversing
the spatial bond uses the actual inverse on both slices.

For a column $M$ into the $o$ sector satisfying (3) we claim
$$
 \boxed{\displaystyle
  \langle JM,(1-\mathcal R_{xy}) JM\rangle_w
       \le C_J\left[\langle M,(1-\mathcal R_o)M\rangle_w
                                +C_J h\|M\|_w^2\right]+O(e^{-cNh}).} \tag{6}
$$
The constants may depend on the fixed path and the polynomial
bound (3). The argument also applies if the left side uses
$1-\theta h-\mathcal R_{xy}$ with $\theta\ge0$.

Here are details for the terms that mix different quaternion
components. Before any Gauss projection take, for each distinct
bond used in $J$, the normalized fundamental column $U_f$ and
tensor all of them, repeating factors for repeated occurrences.
Keep the original adjoint index of $M$. Inverses on $SU(2)$
are real linear in the four quaternion coordinates. Adjoint
entries are quadratic there. Thus $JM$ is obtained from this
tensor multiplication $D M$ by a **constant** linear map of
finite norm on the extra coordinates. Use exactly the required
degree on every bond, including the single factor $U_e$.
For the moment use $T'$ with the appropriate extra identity on
both full output spaces. The constant map commutes with it.
Consequently the positive part of the form $1-r$ on $JM$ is
bounded by the same form with its positive part on $DM$, times
the squared map norm. By (4) above $r>1+h$ contributes an
exponentially small error on $DM$. Between $1$ and $1+h$ the
negative part costs at most $h\|M\|_w^2$. On $JM$ and $M$
the full transfer agrees with its indicated singlet restriction.

It remains to bound the signed form on the isometry $D$.
Contracting its coordinates multiplies each used kinetic
kernel by $q_0(V_f U_f^{-1})^{d_f}$, where $d_f$ is its
degree. The resulting convolution dominates $(1-2h)^{d_f}$
times the original in positive operator order. For one power
this is [one-bond insertion (1)–(2)](wilson_static_pairs_dec19.md)
at doubled spin one, before thermal averaging. More explicitly,
the multiplier ratio on doubled spin $l$ is
$$
  1+\partial_\beta\log\lambda_l(\beta)\ge1-2h,\qquad
  \lambda_l(\beta)=2e^{-\beta}I_{l+1}(\beta)/\beta
$$
by [the Bessel inequality (8)](../wilson_signed_electric_flux/README.md).
Further multiplication of a central kernel by $q_0$ sends
nonnegative multipliers to nonnegative multipliers by the
spin product rule. In particular apply this operation to the
**difference** between the once-modified kernel and
$(1-2h)$ times the original. It follows that the twice-modified
kernel dominates $(1-2h)$ times the once-modified one. Applying
it to each successive difference proves the stated iteration.
Multiply
over bonds and take the common congruence by $B^{1/2}$.
For $d$ the total degree,
$$
 \langle DM,(1-\mathcal R_{\rm full})DM\rangle_w
   \le \|M\|_w^2-(1-2h)^d\langle M,\mathcal R_o M\rangle_w .
$$
For a general $M$, use (4) once more to bound
$\langle M,\mathcal R_o M\rangle_w\le\|M\|_w^2+O(e^{-cNh})$.
This proves (6), including for a path that passes over the
marked bond. It avoids dropping the antisymmetric matrix part
of the pair kernel on the triplet.

## 3. A neutral trial with an arbitrarily small excess

Let $0<\epsilon<1/8$ be fixed and
$t=1-(1/2-\epsilon)h$. Put $S_{xy}=t-\mathcal R_{xy}$.
There is a fixed real polynomial path combination $A$ of norm
bounded independently of the cutoff, with
$$
 \boxed{\begin{aligned}
   \|(P-A)/\sqrt h\|_w&\le C_A,\\
   \limsup h^{-1}\langle A,(S_{xy})_+ A\rangle_w&\le2\epsilon .
 \end{aligned}}                                                       \tag{7}
$$
Indeed take the fixed trial of
[singlet insertion §1, (2)](wilson_neutral_coulomb_dec20.md),
blob **528650b62148ca6ade27c99d6d2f027137dcbb61**, using the
fundamental and dual with their unit matrix singlet. Its
energy is $1/2$. The trial is a finite linear combination of
transports with coefficients summing to one. Each difference
from $P$ telescopes over a fixed list of elementary spatial
faces by exchanging neighboring steps in the lift and removing
inverse pairs. This gives the first bound by the spatial
second moment there. It also represents $(P-A)/\sqrt h$ as
a fixed sum with one scaled face difference per term. The
trial inequality gives
$$
 \langle A,(1-\mathcal R_{xy}) A\rangle_w
            \le h(1/2+\epsilon+o(1)),\qquad \|A\|_w^2\to1 .
$$
The negative part at threshold $t$ is exponentially small
by (2),(4) at any fixed $b$ strictly between $1/2-\epsilon$
and $1/2$. This proves (7). The finite trial depends on
$\epsilon$ and will be held fixed until the last limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
