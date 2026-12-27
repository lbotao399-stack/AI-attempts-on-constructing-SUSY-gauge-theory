# Positive energy and closed supercharges for states made with internal coincidences

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F03, F04, F05, F06, F08, F09 and F10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Ward (1)–(5)](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Orders (1)–(5)](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Cone (5)–(6), Proposition 1 and Theorem 3](overlap_forward_cone_dec26.md)
  **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**.
* [Charges §§1–2, (5)–(8)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Projection to the current multiplet, Lemma 1, Proposition 2, (7), (8), (11)](overlap_higher_projection_dec26.md)
  **b10f9f6848ef295404d57761261cc4d8e24e401d**.
* [Symmetry (1)–(7), §§7 and 9](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Generation §1 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.

## 1. Descent from currents to classes

Use the $\mathcal H^{e_4}$ of Outer (1) on the
selected four-space functional with zero vacuum
energy density. It is the common massless adjoint
Majorana overlap, spin antiperiodic on all four
axes, periodic SU(2) links, trivial center
background, with every saturation and the original
vacuum denominator. Take the microscopic limit
before the selected period limit. We require all
the hypotheses of Outer and Ward.

Drop the axis subscript on the classes, reflection
$\Theta$, Hamiltonian $H$ and spatial momentum
$\mathbf P$. Write $\Omega=[1]$. Take $\mathcal D_0$
to be the span of $\Omega$ and **all** classes
$[E]$ of completed polynomial products in
$x_4>0$ with compact smooth joint tests. Write
$\mathcal H=\mathcal H^{e_4}$. The separated
multiplet subspace is the range of $P_{e_4}$ in
Outer §2. The following argument works on
$\mathcal H$, without taking $P_{e_4}=1$.

Use real enclosing profiles supported in the
open half containing $E$ and the odd fluxes
of Ward §1. They preserve the set of words
used for $\mathcal D_0$. Their profile
independence holds against all reflected
products by Outer §3. Put
$$
       Q^0_\alpha[E]=[\mathsf q_\alpha E],\qquad
       \overline Q^0_{\dot\alpha}[E]=[\bar{\mathsf q}_{\dot\alpha}E],
       \qquad
       Q^{0\dagger}_\alpha
           =-\sum_{\substack{\dot\beta=1,2\\\mathrm{Weyl\ components}}}
                    \mathsf S_{\alpha\dot\beta}\overline Q^0_{\dot\beta}.
$$
Here $\alpha$ and $\dot\alpha$ are components of
the two chiralities, $\mathsf S=\mathsf C\gamma_4$
with the charge matrix $\mathsf C$ of Charges.

To check descent, apply Outer (4) to $(\Theta E)F$,
with disjoint lower and upper plateaux. For
homogeneous $E$ its lower term uses
$$
  \mathsf q_\alpha(\Theta E)
      =(-1)^{|E|}\Theta\Big(
         \sum_{\substack{\dot\beta=1,2\\\mathrm{Weyl\ components}}}
          \mathsf S_{\alpha\dot\beta}\bar{\mathsf q}_{\dot\beta} E\Big)
$$
in the pairing. This is Cone (6). Only the
reflection of the external single current and
order reversal are used. The former is unchanged
on the common representatives by Selection §2
and Outer §4. The latter holds on the completed
list by Translations (9)–(10). The sign of
moving the upper current across $\Theta E$ is
the same. Thus
$$
      \langle[E],Q^0_\alpha[F]\rangle
             =\langle Q^{0\dagger}_\alpha[E],[F]\rangle .            \tag{1}
$$
This identity holds first on representatives,
then extends by linearity. If a representative
of $[F]$ has norm zero take for $E$ its own
image under the enclosing operation. That
image is null. Apply the same argument to
the opposite chirality. This proves descent
and closability of all four rows. The empty
word allows zero profile, so all kill $\Omega$.
Translating the enclosing profiles proves
commutation on $\mathcal D_0$ with the heat
operators and both spatial shifts.

By the derivative argument of Outer §1 and
the test sign in Ward (2),
$$
           [D_4 E]=H[E],\qquad [D_k E]=\mathrm iP_k[E]
                       \quad (k=1,2,3).
$$
All these generators preserve $\mathcal D_0$,
as do the charges. Ward (4) can be paired
with any reflected word. For products of
operators choose nested profiles by taking
the inner representative first. With the
unscaled constant $a>0$ of Ward §3 and
$\sigma_k=\mathrm i\,t^k\mathsf S^T$
of Charges (5), $t^4\mathsf S^T=1$, we get
on $\mathcal D_0$
$$
   \begin{aligned}
      \{Q_\alpha^0,Q_\beta^0\}
           &=\{Q_\alpha^{0\dagger},Q_\beta^{0\dagger}\}=0,\\
      \{Q_\alpha^0,Q_\beta^{0\dagger}\}
           &=a\Big(H\,1+
                \sum_{\substack{k=1,2,3\\\mathrm{spatial\ metric}}}
                      P_k\sigma_k\Big)_{\alpha\beta}.
   \end{aligned}                                                     \tag{2}
$$
Here $1$ on the right is the spin identity.
In particular the minus in the barred adjoint
row cancels the minus from Ward (4).

## 2. The spectrum on the whole positive form

Take a unit two-component spinor $\xi$,
$Q_\xi^0$ the linear combination with coefficients
$\xi_\alpha$, $Q_\xi^{0\dagger}$ the corresponding
adjoint row with conjugate coefficients. By
(1)–(2), for $\psi\in\mathcal D_0$,
$$
   \|Q_\xi^0\psi\|^2+\|Q_\xi^{0\dagger}\psi\|^2
      =a\langle\psi,(H+\mathbf n\cdot\mathbf P)\psi\rangle ,
      \qquad n_k=\xi^T\sigma_k\bar\xi .                              \tag{3}
$$
These $\mathbf n$ range over the unit sphere by
the Pauli relations in Cone (24). This positivity
on an invariant set determines the spectrum.
Here is a direct use of all the spatial shifts.

Let $\mu$ be the joint spectral measure of
$H,\mathbf P$ in $\psi$, with energy variable
$E'$ and momentum $\mathbf p$. It has finite
first moments by §1. For
$d\lambda=(1+E'+|\mathbf p|)\,d\mu$, the
linear span of the functions
$$
       e^{-lE'}e^{-\mathrm i\mathbf x\cdot\mathbf p}
       \qquad(l=0,1,\ldots,\ \mathbf x\in\mathbb R^3)
$$
is dense in $L^2(\lambda)$. Indeed a function
orthogonal to it gives by conjugation against
$\lambda$ a finite complex measure. For each
$l$ its weighted projection to momentum vanishes
by uniqueness of the Fourier transform. Thus
on every momentum Borel set its projection to
$e^{-E'}\in[0,1]$ annihilates the polynomials,
so is zero. The energy coordinate is recovered
on $(0,1]$ and rectangles determine the whole
measure. This proves density.

Equation (3) on the corresponding finite
combinations of shifted vectors gives
$\int(E'+\mathbf n\cdot\mathbf p)|g|^2\,d\mu\ge0$
for every $g$ in that span. The quadratic form
is continuous in $L^2(\lambda)$. Test the
indicator of the strict negative set. Intersect
the resulting full-measure sets for a countable
dense set of directions. This yields
$E'\ge|\mathbf p|$, including at $E'=0$.
The spectral projection on the complement
therefore kills a dense subspace. We obtain
$$
                    \boxed{H\ge|\mathbf P|\quad\text{on }\mathcal H.}   \tag{4}
$$
The same argument in the transported frames
applies on every oriented coordinate axis.
No analytic continuation of a collided test
was used to infer (4).

## 3. Closures and products

Write $Q_\alpha$ for the closure of $Q_\alpha^0$.
The following conclusions of Cone Theorem 3
hold with the space and domain of §1.
The adjoint is the closure of $Q_\alpha^{0\dagger}$.
Both operators contain $D(H^{1/2})$ in their
domains and satisfy
$$
  \|Q_\alpha\psi\|^2+\|Q_\alpha^*\psi\|^2
    =a\langle H^{1/2}\psi,H^{1/2}\psi\rangle
          +a\langle\psi,\mathbf n_\alpha\cdot\mathbf P\psi\rangle
    \le 2a\|H^{1/2}\psi\|^2 .                                       \tag{5}
$$
Here $\mathbf n_\alpha$ is the vector in (3)
of the corresponding coordinate spinor and
the momentum term is read as a form by (4).
The closed rows commute with spatial translations
and bounded functions of $H$. Formula (2) holds
with the closed charges and their Hilbert adjoints
on $D(H)$.

Indeed $\mathcal D_0$ is a core for each positive
power $H^s$. First apply $e^{-tH}$ to a vector
in $D(H^s)$, then approximate its input in norm
from $\mathcal D_0$ for fixed $t>0$, using the
bounded operator $H^s e^{-tH}$. Finally let $t$
decrease to zero in graph norm. This proves (5)
for the two closures by (3)–(4). By (1) the second
closure is contained in the Hilbert adjoint.
For $\psi\in D(Q_\alpha^*)$ test against the
core in (1), commuting heat through $Q_\alpha^0$.
Then
$$
          Q_\alpha^* e^{-tH}\psi=e^{-tH} Q_\alpha^*\psi .
$$
For $t>0$ the vector on which the adjoint acts
is in $D(H^{1/2})$, hence in the domain of the
second closure. Taking the graph limit proves
the reverse inclusion. Applied to each symmetric
real combination $Q_\alpha^0+Q_\alpha^{0\dagger}$
and $\mathrm i(Q_\alpha^0-Q_\alpha^{0\dagger})$
the same argument proves essential self-adjointness.

The graphs of the closed rows reduce the simultaneous
heat operators on both entries by symmetry of
these bounded operators and invariance. This gives
the asserted commutation by spectral calculus.
Spatial shifts preserve the graphs in both
directions. Thus each row sends $D(H^{s+1/2})$
into $D(H^s)$ for $s\ge0$, by applying the bound
on bounded energy intervals and using closedness.
Each product of two rows on $D(H)$ has norm
bounded by $2a\|H\psi\|$. Extend (2) using the
core for $H$. In particular all finite charge
products preserve
$\mathcal D_\infty=\bigcap_{j\ge1}D(H^j)$.
The same is true on $\mathcal D_0$ by construction.
The joint kernel of all the rows equals the
invariant subspace. One inclusion follows by
(5). For the other, heat-regularize any common
kernel vector and take the spin trace in (2)
to get $2aH e^{-tH}\psi=0$, then use (4).

These charges extend the separated ones of
Symmetry Theorem 4. More precisely, the old
subspace reduces them. On the old separated
polynomial core the fluxes give the old
operators since the chosen shell produces
a separated word and all separated norms
agree. That core is dense and heat invariant,
so the same graph argument as above on the
old space proves it is a core for both old
adjoint rows. Thus the enlarged graphs contain
the old graphs for each row and its adjoint.
Pairing with the old adjoint domain now shows
$P_{e_4}\psi$ is in the old domain and the
projection of the image equals its old image.
The same proof with the two rows exchanged
gives reduction. No independent multiplicative
constant has been introduced on additional
states.

## 4. Euclidean operator insertion and commutator

Take a completed product $E$ with support
strictly in $0<x_4<\tau$ and finite $\tau>0$.
On $\mathcal D_0$ put
$$
       \mathbf O(E,\tau)[F]=[E\,T_{\tau e_4}F].
$$
This operator is well defined and closable.
Indeed, for $E'=\Theta(T_{-\tau e_4}E)$,
$$
 \begin{aligned}
   \langle[G],\mathbf O(E,\tau)[F]\rangle
     &=\omega\big((\Theta G)E\,T_{\tau e_4}F\big)\\
     &=\omega\big((T_{-\tau e_4}\Theta G)
                              (T_{-\tau e_4}E)F\big)\\
     &=\langle\mathbf O(E',\tau)[G],[F]\rangle .
 \end{aligned}
$$
The last line uses reversal without any further
permutation. Thus a zero class of $F$ gives
a zero image by density and the adjoint has
dense domain. The images lie in $\mathcal D_0$.
For homogeneous $E$, splitting a plateau between
the slab and the translated positive word gives
$$
   \boxed{\displaystyle
    Q_\alpha\mathbf O(E,\tau)-(-1)^{|E|}\mathbf O(E,\tau)Q_\alpha
                      =\mathbf O(\mathsf q_\alpha E,\tau)
                   \quad\text{on }\mathcal D_0 .}                   \tag{6}
$$
Use a profile for $E$ supported inside the slab,
and translate the other profile by $\tau e_4$.
On the right one may insert the full list of
contacts in Ward (1), since the shifted word
and the reflected test of (6) lie outside the
chosen profile. Thus (6) includes the numbers
and all nonsingleton terms on the original
test. The opposite chirality and the adjoint
combination obey the corresponding identity.
Every core vector is obtained by such products
on $\Omega$ and linear combinations, using
$\tau$ above the support for each vector.

These are Euclidean slab operators, with the
translation interval retained. The proof gives
no unsmeared operator at a sharp time, exchange
of arbitrary spatial regulator limits, uniqueness
of an invariant state, or strictly positive
spectral gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
