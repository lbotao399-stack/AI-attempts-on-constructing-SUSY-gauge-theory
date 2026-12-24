# A contraction through the actual ternary chain on arbitrary kets

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [occupied words (1)–(6)](overlap_occupied_words_dec24.md)
through **c154e87c6cf4a3a859260a881ff303897cacc938**.
Here the maps $Q$ are precisely the real, spin blind, increasing
coordinate tree coisometries of [actual blocking §§1–4](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
Gauge variables are pushed by the original triple links with
Haar Jacobian one. All identity statements are before any
inequality and allow arbitrary retained gauge tests.

## 1. Transformation of a complete density

Use the dimensionless field $\chi_k$ at width $h=3^k$,
with $\chi_0=\lambda$. At fixed gauge arguments let $Z_h(\eta)$
be its complete source polynomial, including any earlier
insertions as coefficients. Recover the ket $v_h$ uniquely by
$$
 d_h=\frac{1+h^{-1}}2,\qquad
 Z_h(\eta)=e^{d_h\eta^TC^{-1}\eta/2}\Phi(v_h;\eta).                   \tag{1}
$$
The scalar $d_h$ is the original fine contact divided by $h$
plus the accumulated noise $c_h=(1-h^{-1})/2$. At $h=1$
the unmarked ket is exactly $\Psi$ at zero mass. At other
masses use occupied words (4). In all cases (1) is reversible
since the source Fourier transformation of the finite density
takes ordered coefficients to signed complementary coefficients,
the contact factor is invertible, and $\Phi$ is unitary.

At this step set $S=3^{-1/2}Q$ from fine to coarse. Denote the
map on kets by $\mathcal C$, defined on **all** vectors by
$$
            \Phi(\mathcal C v;\eta)=\Phi(v;S^T\eta).                \tag{2}
$$
Indeed the normalized kernel contributes
$e^{\eta^TC^{-1}\eta/6}$ and substitutes $S^T\eta$ in $Z_h$.
The input contact contributes $d_h/3$ in units of the coarse
contact. The equality $d_h/3+1/3=d_{3h}$ proves (2).
For a gauge integral, (2) is inside the original fiber integration
and uses the corresponding fine links. The normalized Gaussian
already includes $3^{-6V_c}$ for $V_c$ coarse sites.
There is no stepwise division by a conditional vacuum.

In degree $n$ of $\Phi$ the map is the exterior power
$\bigwedge^n S$. Let $\operatorname{pr}_n$ select that degree
on the respective ket by the unitary $\Phi$. The full
coefficient norm satisfies
$$
 \|\operatorname{pr}_n\mathcal C v\|
 \le 3^{-n/2}\|\operatorname{pr}_n v\|,\qquad
 \langle\Omega_{+,c},\mathcal C v\rangle=\langle\Omega_+,v\rangle.    \tag{3}
$$
Subscript $c$ denotes coarse slots. The singular values on
the surviving exterior subspace are all exactly $3^{-n/2}$.
The complement is the kernel. This includes $n$ above coarse
rank, when the entire input degree is lost to the unmarked map.
Insertions are applied at their own levels before any such
compression.

For example, for the norm of the final ket from a vector-valued
input measure use the integral of the fiber norm against its
variation measure (equivalently the total variation in the
Hilbert norm). The triangle inequality in each fiber and (3)
bound it in degree $n$ by $h^{-n/2}$ times the input degree
variation through width $h$. No assumption of Gaussianity after
a gauge integration enters. The degree here counts changes
from $P_+$, rather than the occupied particle number. From
(5) of occupied words the difference of the two chiral counts
is preserved by (2), separately on each fine index.

## 2. All insertions, with their birth times

Write $X_c$ for (1) of occupied words at the coarse level.
Comparing coefficients of any preceding word gives
$$
 X_c\mathcal C=\mathcal C(S X),\qquad
 \mathcal C X^\dagger=(S^T X_c^\dagger)\mathcal C .                 \tag{4}
$$
The second identity follows also because $X_j^\dagger$ is
right multiplication by $\eta_j$ under $\Phi$. Moving it left
against a selected word contracts its matching slot and gives
the sign of bringing that slot to the right end.

For an insertion on the **right** of any later fields use
the operator column $\mathrm i(X-d_h C^{-1}X^\dagger)$ at
width $h$. To evaluate a word ordered from coarsest to finest,
start with the even physical ket. At each level act with that level's
word, in its displayed order, then apply (2) to reach the next
level. Pair the last vector with its own $\Omega_+$. An arbitrary
original order uses the sign of the stable sort of the odd
letters. These are rules for the undivided integral.

For an **ordinary source** ket in (1), the field value for
$n$ letters is $(-1)^{n(n-1)/2}$ times the contact-expanded
coefficient, by moving sources past fields. Moving adjoints
left as in occupied words §2 gives that coefficient as the
matrix element of the product of $X-d_h C^{-1}X^\dagger$.
The sign is $\mathrm i^n$ for even $n$, and
$\mathrm i^{n-1}$ for odd $n$. Thus for an arbitrary starting
ket in (1), a calculation with $\mathrm i$ per letter on
a total of $n$ letters needs the final factor
$\mathrm i^{-(n\bmod 2)}$. For the physical starting ket
all odd totals vanish. For a direct update of an ordinary
source ket by $k$ rightmost fields, multiply the unphased
operator word on output parity $n\bmod 2$ by
$(-1)^{nk+k(k-1)/2}$. This is the ratio of the field-order
signs at $n+k$ and $n$. Here occupied number and source
degree have the same parity since the bra has even rank.

Equivalently, start even and **carry** the ket after $k$
earlier letters including their $\mathrm i^k$ factor. For any
remaining $n$ letters the field value is $\mathrm i^n$
times the contact expansion of this carried ket. This holds
initially by evenness. Appending a rightmost letter to the
future word gives the operator rule above, and a Gaussian
pairing in field order supplies the negative of the source
covariance, canceled by $\mathrm i^{-2}=-1$ on stripping
the two factors. Hence (2) applies at every step. To convert
this carried ket back to the ordinary source ket of (1), multiply
by $\mathrm i^{k\bmod 2}$, since only $n$ of the same parity as $k$
contributes. In particular a single odd intermediate mark
has a phase even though the final physical word is even.

Explicitly a pair of widths $h\le h'$ has, besides the fine
centered word, a source contraction from the earlier contact
$$
 d_h\sqrt{h/h'}\,Q_{h'}Q_h^T C^{-1}
  =\frac1{\sqrt{hh'}}\left(1+\frac{h-1}{2}\right)
                                Q_{h'}Q_h^T C^{-1}.                 \tag{5}
$$
The two $Q$'s on the right are composed maps from the original
lattice. Equation (4) pulls the later $X$ back through the
chain until it meets the adjoint at width $h$. Its
anticommutator gives exactly (5). Moving the adjoint further left
past all available later letters kills the term. Iteration generates
every disjoint collection of pairs with its Pfaffian sign. Thus
even words with marks at intermediate scales need no additional
state of stored noise variables.

In the physical units of [joint kernel (1)–(3)](overlap_joint_kernel_dec24.md),
blob **50907fe5a28c16106122195226200267b9c534e8**,
the factors $(ah)^{5/2},(ah')^{5/2}$ and columns
$(ah)^2Q_h^T f_h,(ah')^2Q_{h'}^T f_{h'}$ give the total
multiplier $a+a(\min(h,h')-1)/2$ on the latter columns.
This contains both the fine contact and the exact unequal-time
noise. At the finest level the equation insertion uses the
full row $F D_m$ and its specified factor
$\exp(-\xi^T F D_m C^{-1}F^T\xi/2)$. Its self-pair vanishes
after subtraction, and a mixed pair leaves $F C^{-1}$ on
the ordinary fine row. These follow by square completion at
positive mass, then undivided polynomial continuation to zero.
No equation absorbs a noise birth.

## 3. Measured operators and normalization

For a complex row $f$ and real $d$ the anticommutator of
$f(X-d C^{-1}X^\dagger)$ with its adjoint is
$(1+d^2)\|f\|^2$. The two summands in that anticommutator
are positive. Together with (3) this gives for any ordered
list at fixed links and starting ket $v$
$$
 \left|\text{word value}\right|
 \le \|v\|
 \prod_{\substack{j\\\mathrm{letters}}}
           (1+d_{h_j}^2)^{1/2}\|f_j\| .                            \tag{6}
$$
On any unmarked stretch with input supported on degrees at
least $n$, one gains the inverse width ratio to power $n/2$
in (6). This also holds on fixing an intermediate degree
by a projection on that stretch. The estimate is in the
starting ket's units. For $\Psi$ these are pure gauge units.
It does not remove the price of $Z_1/Z_0$ by itself.

For use with the running free projections one can read (1)
at source argument $\eta/\sqrt{d_h}$, retaining its inverse
conversion at every physical letter. The contact then equals
the unit fine contact, and (2) is read with
$$
 S=\sqrt t\,Q,\qquad t=\frac{d_h}{3d_{3h}}=\frac{h+1}{3h+1}.         \tag{7}
$$
The two expressions are conjugate by multiplication by
$d_h^{-n/2}$ in degree $n$, so (7) makes no change to
the physical fields or the definition of the kernel.
In particular the mass, the fine equation factor and
the multiplier (5) stay fixed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
