# The equation contact of a local color row at the observing scale

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [equation (1)–(4)](overlap_mixed_equation_dec25.md)
through **6f4e66f4544fe254246f2ac3276a7d5459ec6f6d**,
[local (1)–(2)](overlap_spectrum_local_dec25.md),
blob **af006d4f00404d74786b2e850dc0c08e95e4c1a1**,
and [the density at the stop](overlap_division_target_dec24.md),
blob **6936a3f4221a396b3ca9ba879d862c113940fb99**.
Constants are for fixed period $d$ with the onsets of
[moments §1](overlap_spectrum_moments_dec25.md).
The test coefficients may be complex.

## 1. Moving the two adjoints to the microscopic ket

At a fine site $u$ take an equivariant adjoint color
column $h_u$ in each spin slot on a fixed local stencil,
bounded Borel with envelope $C(1+y)^C$ as in local §1.
Put $v_u=a^2 h_u$ and $F=a^{-1/2}v^T$.
First take one chirality $\sigma$. Write
$f=F C^{-1}$, $f'=\bar f J_{\rm spin}$. The contact of
equation (1) has $e=f B_t^T$ and $e'=f' B_t^T$ because
the column is real and spin blind.
For the substitution on the original ket write
$\mathcal C_t$ for the map of [chain (2)](overlap_occupied_chain_dec24.md)
using $B_t$ and the indicated waves. Thus
$$
 \sigma(e\zeta)(e'\zeta)T
       =\Phi\!\left(\mathcal C_t\,
               \sigma(f' X^\dagger)(f X^\dagger)\Psi;\zeta\right).
                                                                    \tag{1}
$$
The two letters on the right are reversed, since each
adjoint is right multiplication in the coefficient
algebra. The microscopic ket is even. There is no
adjoint operation on the scalar coefficients in
$f X^\dagger$.

Each row in (1) is a sum of terms of site size at most
$C a^{3/2}(1+y)^C$. In the plus chirality $X^\dagger$
is a rotated removal and in the minus chirality it is
a creation. Both letters therefore have the same
creation-minus-removal charge, opposite to the
charge of $X$ at that chirality. A single one is odd.
The product has charge two modulo four. No nonempty
sublist permits a scalar extraction. This uses the
actual charge rule of [startup §1](overlap_occupied_startup_dec24.md),
including the flagged terms.

## 2. The first step and its successors

On the first step use raw $X^\dagger$ in place of
$X$ on the leftmost list in
[sites §2](overlap_division_sites_dec24.md).
Here is the justification for the same polynomial
bound as local (1).

* On this list a nonzero selection uses distinct raw
  coordinates after expanding the constant spin matrices.
  The anticommutator of any two of its letters vanishes.
  A creation uses the creation end and a removal the
  removal end of [rectangular (6)–(7)](overlap_occupied_determinant_dec24.md).
  Those identities are for the actual ordered string of
  canonical letters. Omit just the argument projection on
  the raw end and retain the compatible graph factor.
  The two possible ordered contractions with the subsequent
  lists are both in [curved transfer §4](overlap_occupied_curvature_dec24.md).
  In particular the order in a contraction is determined
  **after** the indicated change of letter. The finite
  letter choice, the three-list acceptance count and the
  absolute row bounds of sites §2 are unchanged.
* At fixed raw coordinates the coefficients still
  depend on the same held links. The tree rotation
  acts on the same real adjoint color. The chart
  changes, protectors, derivatives through six on
  marginal densities and seeded tests in local §1
  give its $Q=C(1+y)^C$ estimate. This also applies
  when the two selected stencils overlap. The two
  directions are multiplied by distinct odd variables
  in the exponential. Its mixed coefficient gives
  the prescribed product with the sign of moving
  one variable past the other letter.

After the first step use the ordinary increment
arrays. Let $D_p(r)$ be the sum for $p$ of these
directions of the per-anchor norms of
[connected (1)](overlap_division_connected_dec24.md)
after $r$ steps, at unit radii. For $p=1,2$ one has
$$
          D_p(r)\le Q_1^{2p-1} a^{3p/2} L^{3pr/5},
          \qquad 1\le r\le N-t,\qquad Q_1=C(1+y)^C .               \tag{2}
$$
The raw bound gives the first step. By
[linear (1)](overlap_division_linear_dec24.md)
the multipliers with preimage counts are
$C L^{1/2}$ and $C L$, bounded by
$L^{3/5}/2$ and $L^{6/5}/2$ with the choices of
local (2). At degree two the only additional
term has size at most $C p_{N-r}D_1(r-1)^2$
by connected (3). Take $Q_1$ large enough to
pay that term with the other half of (2).
No size assumption on derivatives of the original
$h_u$ enters this recurrence.

## 3. An absolute estimate on the original gauge histories

At the stop $L^{N-t}\le 1/a$, hence
$D_1\le Q_1 a^{9/10}$ and $D_2\le Q_1^3 a^{9/5}$.
In the remaining exponential or disjoint packing
a mixed coefficient is formed with one joint
increment or two separate ones. Summing their
positions costs at most $V_t$ or $V_t^2$.
Use [small §1](overlap_division_small_dec24.md)
for the unmarked absolute sum, target (3) for the
division and the norm of $\xi_t$ in equation §2 for
the reading. With a fixed $C$ the result is
$$
 \begin{aligned}
 0&\le\frac1{\mathcal Z}\int
       \langle\xi_t,\sigma(e\zeta)(e'\zeta)T\rangle\,d\mu\\
  &\le e^{C(1+x_t+w_0)V_t}
                    (V_t+V_t^2) Q_1^3 a^{9/5}.
 \end{aligned}                                                       \tag{3}
$$
Indeed the signed integration of (1) is performed
**before** estimating the resulting arrays at $t$.
Nonnegativity of the particular scalar in (3) follows
pointwise from equation (3). For the other factor
in equation (4) use [variation (4)](overlap_division_variation_dec24.md).
On the stated onsets the product of fixed volume
prices is bounded by a power of $1+y$. Since
$y=x+N\ell$ and $a^{-1}=n_0 L^N$, (4) there gives
$$
       \boxed{\displaystyle
         \frac1{\mathcal Z}\int\|(e\zeta)T\|\,d\mu
                      \le C_d a^{4/5}.}                            \tag{4}
$$
The triangle inequality includes both chiralities.
The estimate allows all the local columns of
[contacts §1](overlap_spectrum_contacts_dec25.md),
including the zero convention for a polar factor
at rank loss. A bounded multiplier on a history
or a norm-one test of the resulting ket is free
in (4). It need not have been available inside
the integration used in (3). The result bounds
the contact **on the ket**. It does not bound
the separate norm of $F C^{-1} B_t^T$ by this power.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
