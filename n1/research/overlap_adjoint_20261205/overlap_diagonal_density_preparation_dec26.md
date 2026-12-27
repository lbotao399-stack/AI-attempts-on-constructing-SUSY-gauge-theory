# Preparing one vacuum sector by two distant low-field insertions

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

* [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)
  **8b774d4f37e5013115ad45d2af33023fc6f9d25b**.
* [Tempered (1)–(4)](overlap_diagonal_density_tempered_dec26.md)
  **d86d12b4a6a882aa7330ddf524ee465583071b7c**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Local (1)–(4) and corollary](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Generation §1, Theorems 1–2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors §§1, 4, (1a), (2)–(6) and Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Boundary selection §§1–4](np-D12-central-sector-selection-boundary-dec27.md)
  **b9eca4d02f930e260e222476bee81e28c995c7cc**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.

## 1. Selecting the sector before the probes

Use the common sequence of Selection with zero
vacuum energy density and the full-measure set of
polynomial sectors in Fibers and Tempered. Keep
the massless adjoint Majorana overlap, periodic
SU(2) links, spin antiperiodic on four axes,
trivial center background, every saturated
coefficient and the one original vacuum.
The microscopic limit precedes the period limit.

We give a boundary prescription for the sector
choice of Boundary selection §1. This choice
allows a further countable intersection of good
sets before selecting a point. The proof gives
a sequence of polynomial insertions in the
original expectation. No assertion is made
that empty boundary data in the bare torus
already select a pure state.

Use the measure $\mu$ and the sector functionals
$\omega_\lambda$ of Fibers. Take a countable list
$E_i$ of compact polynomial tests containing
dense lists of joint profiles on every compact
rational box, in every finite list of field basis
directions. Write $z_i(\lambda)=\omega_\lambda(E_i)$.
They are bounded by Tempered (3). Include the
identity. For the map $\lambda\mapsto(z_i(\lambda))_i$
into the countable product of closed complex disks
of the respective bounds, the preimage of the
support of its image probability has measure one.
Indeed the complement of that support is a countable
union of open sets of measure zero.

Include this condition in the good set in Boundary
selection §1, together with all sector identities
in use. To recall the selection, the countable
real-time central readings there generate the
completed central measure algebra. On a Borel set
of full measure their coordinate map is injective
and has Borel inverse onto its image. In that
image fix a compact subset of probability greater
than $1/2$ and a fixed enumeration of its real
coordinate projections. Successive minimization
gives nested nonempty compact sets whose common
point is unique since the coordinates separate.
Use the inverse at this point and call the resulting
sector $\lambda_*$. Neither the compact subset nor
the enumeration depends on a subsequent interior
test. This choice need not be canonical.

For each $j\ge1$ put
$$
  B_j=\{\lambda:\ |z_i(\lambda)-z_i(\lambda_*)|<2^{-j}
                              \text{ for }1\le i\le j\},
   \qquad f_j=\mathbf 1_{B_j}/\sqrt{\mu(B_j)}.
                                                                    \tag{1}
$$
Membership in the support gives $\mu(B_j)>0$
even if $\{\lambda_*\}$ has measure zero. The
vectors $f_j\Omega$ in the direct integral have
norm one and are translation invariant. Uniform
continuity in the tests, in the sense of Tempered
(3) with one bound for all sectors, gives
$$
      \lim_{j\to\infty}
       \int_\Lambda |f_j(\lambda)|^2\omega_\lambda(E)\,d\mu(\lambda)
                         =\omega_{\lambda_*}(E)                     \tag{2}
$$
for every compact completed product $E$. Indeed
for $E_i$ the error is bounded by $2^{-j}$ when
$j\ge i$. Approximation by one fixed dense test
and the uniform bound prove (2) for the given
$E$. In particular no convergence of $f_j$ in
the Hilbert space is needed.

## 2. Low fields can be kept in a fixed box

Choose one open box with compact closure in
positive time. There exist even $W_j$, consisting
of finite linear combinations of the identity
and separated words in the $30$ fields of
dimensions $3$ and $7/2$ in that box, such that
$$
                       \|[W_j]-f_j\Omega\|\le2^{-j}.                 \tag{3}
$$
To prove density with the box imposed, apply
the lemma of Slab to lists drawn **only** from
these fields. The proof by analytic continuation
of the point vectors is for each list separately.
Thus orthogonality to its words with strictly
ordered supports in the box implies orthogonality
to the same words throughout the positive half.
The continuous separated point vectors of
Operators Lemma 2(c) then give orthogonality
to every separated smearing of that list.
The identity and all these lists are total
by Generation Theorem 2(b) and Local. Centered
or uncentered low fields have the same span
with the identity included. Odd words have
zero invariant projection by Sectors Theorem 1.
The parity subspaces are orthogonal, so discarding
the odd part cannot increase the error in (3).

The profiles can be chosen in a countable dense
family on separated boxes, with rational complex
coefficients. For instance enumerate the resulting
finite even combinations and choose the first
with error strictly below $2^{-j}$ in (3). The
degrees and the sizes of the coefficients are
allowed to increase.

## 3. The two reflected insertions

Take any positive times $t_j\to\infty$ and use
$T_{t_j e_4}$ for translation by that time. With
$\Theta$ the original time reflection, we claim
$$
 \boxed{\displaystyle
      \lim_{j\to\infty}
       \omega\big((\Theta T_{t_j e_4} W_j)\, E\,
                               T_{t_j e_4}W_j\big)
           =\omega_{\lambda_*}(E) .}                               \tag{4}
$$
This is the same pair of insertions for every
compact completed product. In particular the
left side with $E=1$ tends to one without a
second division.

Indeed put the supports of $E$ in $-r<x_4<r$.
For $t_j>r$ let $A=\mathbf O(T_{r e_4}E,2r)$.
With $H$ the time generator and
$\psi_j=e^{-(t_j-r)H}[W_j]$, the pairing on the
left before the limit is exactly
$$
         \langle\psi_j,A\psi_j\rangle .
$$
For the first factor the reflection puts its
translation at $-(t_j-r)e_4$, the last factor has
translation $(t_j+r)e_4$, and the translation back
by $-r e_4$ gives (4). The middle coefficient
uses the full prescribed $T$ across any internal
coincidences. The three supports are separated.
The heat is contractive and fixes $f_j\Omega$,
so by (3)
$$
 \begin{aligned}
 \big|\langle\psi_j,A\psi_j\rangle-
       \langle f_j\Omega,A f_j\Omega\rangle\big|
                  &\le (2+2^{-j})2^{-j}\|A\|,\\
 \langle f_j\Omega,A f_j\Omega\rangle
        &=\int_\Lambda |f_j(\lambda)|^2
                      \omega_\lambda(E)\,d\mu(\lambda) .
 \end{aligned}                                                      \tag{5}
$$
The first line uses Slab (2). The second uses
Fibers (4), in particular decomposability for
the completed product. Apply (2) to finish.
This is a boundary preparation with additional
local insertions. It does not assert that the
unmodified mixture is extremal, that any one
finite-degree source selects the sector, or that
the boundary insertions are a positive density
on individual gauge configurations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
