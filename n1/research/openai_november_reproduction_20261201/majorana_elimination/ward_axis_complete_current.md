# The signed insertion on the complete physical current arcs

Wilson–Majorana B08.3.3, [Issue 107][issue], input [3069efea][input]. Li Botao, human operator. OpenAI Codex, calculation. Use the [original two-arc current form][arc] and the [full-Haar insertion][response] from the November marked-source transfer. The vacuum here is always the original thermal $Z_N$. The comparison keeps the physical clock $t=N/3$ and all clover terms on both current legs.

## A temporal face at finite cap radius

In the [sphere-cap insertion][cap], use only the four edges of one temporal plaquette $p$. Write $a=r^2/4$ for the cap area, $b=1-a$, and $1/2\le a<1$. After dividing this four-edge observable by $a^4$, the class function of $U_p$ is
$$
 1+(b/a)^8\sum_{j\ge1\;\mathrm{integer\ spins}}
          A_j(b)^8\chi_j(U_p),\qquad
 A_j(b)=\frac1b\int_0^b P_j(1-2x)\,dx .                               \tag{1}
$$
Here $P_j$ is the Legendre polynomial and $\chi_j$ the spin-$j$ character. Indeed rotation averaging over a sphere cap acts on degree-$j$ spherical harmonics by $A_j$: evaluate the zonal harmonic $P_j$ at its pole. Each edge carries the square of the cap operator. Around the cycle the four kernels compose and one traces the rotation on each harmonic subspace. The complementary-cap identity gives the factor $(b/a)^8$ outside the constants. The cap operator is Hilbert–Schmidt for every fixed $b>0$ and has norm at most one, so this class series converges absolutely even at identity.

Let $T_{p,r}$ denote the original one-step transfer with this normalized face observable inserted, and $T$ the unmarked transfer. At $\beta=4\log N$, $3\mid N$, $N\ge36$, for every $m>-1$,
$$
 T_{p,r}\ \succeq\ \left[1+2^{-15}(b/a)^8\min(\beta,b^{-1})\right]T . \tag{2}
$$
The estimate holds before and after the physical gauge projection. It follows from the one-link convolution. On input spin $(n-1)/2$ the relative eigenvalue for the Wilson kernel times $\chi_j$ is
$$
 \frac{1}{n I_n(\beta)}
 \sum_{k=0}^{\min(n-1,2j)} (n+2j-2k) I_{n+2j-2k}(\beta).
$$
This follows by multiplying characters and retaining every spin from the triangle rule. Every summand is positive. If $n\ge2j+1$, use the terms of orders $n-2h$ for $0\le h\le\lfloor j/2\rfloor$. Each order is at least $n/2$ and its Bessel value at least $I_n$. This gives a lower bound $(j+1)/4$. If $n\le2j$ and $j\le\sqrt\beta/8$, all orders are at most $\sqrt\beta/2$. The Bessel angle integral gives $1-I_k/I_0\le k^2(1-I_1/I_0)\le2k^2/\beta$, using $I_2<I_1<I_0$ and $I_0-I_2=2I_1/\beta$. The sum of the retained dimensions is $n(2j+1)$, giving a lower bound $(2j+1)/2$.

For $j\le1/(2\sqrt b)$ one has $A_j(b)\ge1-j^2 b\ge3/4$. In the unitary spin-$j$ rotation of the weight-zero vector, the zonal coefficient $P_j(\cos v)$ is a convex combination of cosines of frequencies $|k|\le j$; take the spectral decomposition for the perpendicular rotation generator and the real part. Then $1-\cos(kv)\le k^2(1-\cos v)$ and the average of $1-\cos v$ in the cap is $b$.

Put $L=\min(\sqrt\beta/8,1/(2\sqrt b))$. For $L\ge1$, sum the lower bounds through $\lfloor L\rfloor\ge L/2$. Before multiplying by $(b/a)^8$, this gives at least $(3/4)^8 L^2/32$, with $L^2\ge\min(\beta,b^{-1})/64$. For $L<1$ one has $\min(\beta,b^{-1})<64$. The single $j=1$ term gives at least $2^{-8}$ since $A_1(b)=1-b$ and its relative convolution eigenvalue is at least one. For $n\ge2$ the order $n$ term gives one directly. For $n=1$ use $3I_3/I_1=3(1-4I_2/(\beta I_1))\ge1$ at $\beta\ge6$. Both regimes imply (2).

## Both centered-difference lags

Write $s=t-1$ or $t+1$ for the actual separated source clock, $a_s=s-2$ for the short unmarked arc and $b_s=N-s-2$ for the long one. The latter is respectively $2t-1$ or $2t-3$. In either case $b_s=2k+1$. Place the face on the **central time step** of that arc, with its spatial position averaged over the whole slice in a fixed temporal plane. This restores the translation average of the original point probe and summed sink. For a source $\Phi$ let $T_\Phi$ denote its full two-step marked kernel including the native spin projection. The two-arc Gram matrix has entries
$$
 \frac{1}{N^3 Z_N}\operatorname{Tr}_{\rm phys}
          (T_{\Phi_i}^\dagger T^{a_s}T_{\Phi_j}T^{b_s})
$$
with any original sum of spin outputs understood. With the insertion, replace the last factor by $T^k T_{p,r}T^k$ and spatially average. For $c$ equal to the scalar factor in (2), the difference of the inserted Gram and $c$ times the original Gram is positive semidefinite: it is the Hilbert–Schmidt Gram of $T^{a_s/2}T_{\Phi_j}$ times the positive square root of $T^k(T_{p,r}-cT)T^k$, with the same positive prefactors. This holds at **both** neighboring clocks for the complete electric and magnetic sources and all their linear combinations.

For two sources, writing $D$ for this difference, one obtains $|D_{12}|^2\le D_{11}D_{22}$. On any $d$-dimensional principal Gram matrix the inserted determinant is at least $c^d$ times the original, by eigenvalue comparison, including singular matrices. For the limiting single-face insertion $1/[2(1-q_p^2)]$ itself the same Gram inequalities hold with $c=\beta I_0/(2I_1)$ by [the exact kinetic comparison][response]. This insertion also has finite undivided marked integrals at each fixed cutoff.

## The central clock

At $s=t$ the long arc $b_t=2t-2$ instead has a central **spatial slice**. At $m=-1/2$ use the full current $\chi=\chi^E+\chi^B$ with all four spin outputs. Its positive propagated norm on the central slice is nonzero by the [complete-current normalization proof][current]. In the potential-centred representation let $V_s=N^3$, and let $\langle\cdot\rangle_{\chi}$ be expectation in the normalized right-current state at this slice followed by a uniform choice of one of its $3V_s$ spatial plaquettes. The [spatial action bound][action] gives
$$
 w=\langle1-q_p\rangle_{\chi}\le u=
 \frac{C+(16/5)\log R+1}{3V_s\beta},\qquad
 \begin{aligned}
 C&=V_s[39/2+6\log(m+7)+3\log1536+(9/2)\log\beta],\\
 \log R&=V_s(2240+64\log\beta).
 \end{aligned}
$$
Use the same complete current, thermal arcs and spatial average in the singular reading. The function $1/[2x(2-x)]=(1/x+1/(2-x))/4$ is convex on $(0,2)$ with its minimum at one. Jensen's inequality, with $u'=\min(1,u)$, gives
$$
 \left\langle\frac1{2(1-q_p^2)}\right\rangle_{\chi}
   \ge\frac1{2u'(2-u')},\qquad
 \liminf_{\substack{N\to\infty\\3\mid N}}
       \frac{\log\beta}{\beta}
         \left\langle\frac1{2(1-q_p^2)}\right\rangle_{\chi}
   \ge \frac{15}{4186}.                                                \tag{3}
$$
The singular multiplication can first be truncated on the positive central slice and then increased to its Haar-integrable value at fixed cutoff. The constant uses $9/2+(16/5)64=2093/10$. The original Ward numerator subtracts mixed readings at different clocks on two independent histories. The same-clock Gram comparisons and the central spin-summed estimate leave that subtraction open.

[Finite checks](check_ward_axis_complete_current.py) verify the spin sums, the numerical constants and the time-slice placement. Distinct internal OpenAI Codex reviewer `scope_review` checked the complete cut and the translation average.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3069efeabadaf1109422b44343b4edc15d89f791
[arc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[response]: ward_full_haar_plaquette_response.md
[cap]: ward_signed_axis_insertion.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
[action]: ../rg/ACTUAL_CURRENT_SPATIAL_ACTION_TAIL.md
