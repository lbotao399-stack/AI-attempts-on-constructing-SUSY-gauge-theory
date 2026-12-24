# Three prescribed paths on bounded site data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the thermal sequence and three paths](overlap_thermal_rows_target_dec23.md),
blob **59e8a561bb12c6d94d86b729ec840b5f7800ff8b**, with
[the diagonal estimate (1)–(2)](overlap_thermal_probe_diagonal_dec24.md)
through **9fab092c1ba1980dfb0e3f919556125c335a3c76**.

Use spacing $a$, $\beta=4/g^2$, $\ell=1+\log\beta$ and
either the fixed four-torus or the expanding diagonal there.
Use a fixed compact physical box, the original seam and
any finite list of nested physical widths $1/(32\cdot3^i)$
with fixed nonnegative $i$, and one common grid origin.
On the growing sequence lift the whole box and all its
meeting cells. Use the periodic grid with spin signs on
the fixed torus. Every row has its own choice of width
and of the tree, four runs or six runs. Use **arbitrary**
deterministic arrays $f_i(ax)$ of norm at most one in the
box and zero elsewhere. A tag has column
$$
                    v_i(x)=a^2 R_{i,x}^T f_i(ax)
$$
with the signed adjoint transport of its choice. In particular
the counting norm is bounded by a box constant. We allow
complex data and both chiralities. The common action and
all readings below use
$$
                 a/\sqrt{\ell}\le m\le a,\qquad
        G=mD_m^{-1},\qquad t=m/\sqrt{1-m^2}.                         \tag{1}
$$
The height belongs to passage (1) for fixed sufficiently
large $B$, since $\beta/\log(1/a)$ has a positive finite
limit. The physical bare mass at the lower end tends to zero.

## 1. Two paths ending on time lines

If $v$ is a four-run or six-run column, including $C^{-1}v$
or its conjugate, then
$$
 \boxed{\displaystyle
          \mathbb E_m\|Gv\|^2=\mathbb E_m\|G^\dagger v\|^2
                           \le C\ell^{20}\beta^{-1/16}.}             \tag{2}
$$
The loss here is for fixed arrays uniformly in their values,
with no Lipschitz bound. Let $P=\lceil\beta^{14}\rceil$ be
the length in the six-run prescription and put
$L=\lceil\beta\ell^2\rceil$. Take the spatial covariant shifts
and $K_h$ of [transverse §1](overlap_thermal_rows_transverse_dec23.md),
blob **53fea317e17f13c2a67a9b011fba90155c7e215f**,
with $h=\lfloor\beta^{1/25}\rfloor$.
In the expansion of $\|K_h v\|^2$ equal offsets contribute
at most $C h^{-3}$. For distinct offsets the two endpoint
sites lie on distinct spatial lines at the same time.
The lifts use the same time origins, including across
spatial cell boundaries. Delete the initial $L$ time layers
in the meeting cells at cost at most $CaL$ in the expanded
sum, by counting. Else both paths have a final time run
of length at least $L$, since $P\ge L$. In the slab of the
last $L$ bonds each path uses just its own time line, once.
The connecting spatial shifts use only the fixed exterior
of [passage §1](overlap_thermal_probe_passage_dec24.md).
Apply passage (1) with $Y=1$ and $q=1$ to each term.
Equivalently put both site columns at a common auxiliary
site for the inner product, using the two fixed spatial
paths to reach their respective physical sites. The bound
uses only their deterministic lengths in norm. This gives
$$
                   \mathbb E_m\|K_hv\|^2
           \le C(h^{-3}+aL+\ell^{20}\beta^{-1/16}).
$$
The site powers $a^4$ pay for the sum over the fixed box
enlarged by $3ha$ and the coefficients of the averages
sum to one.

Put $s=\beta^{-1/10}$, $r=\lceil1/s\rceil$. Use the
plaquette multiplier $W(x)$ in [the Wilson form (1)](overlap_tree_window_target_dec24.md).
The expected square at any site is at most $C/\beta$ by
the fixed number of neighboring faces and translated tails
as in passage §3. With $\chi$ the cutoff of
[projection §§1–2](overlap_thermal_rows_projection_dec23.md),
blob **f9e3b8cf1139df9e3271854de6166fed85549e6b**,
the probability of distance at most $r$ from $\{W>s^2\}$
is at most $Cr^4/(\beta s^4)$ at each site. Thus
$\mathbb E_m\|(1-\chi)v\|^2\le C\beta^{-1/5}$.
For every unit $\psi$ in the spectral subspace through
$s$ of $|D|$, the same commutator and Wilson form give
$\|(1-K_h^\dagger)\chi\psi\|\le C h s$. Hence
$$
 \mathbb E_m\|\mathbf1_{[0,s]}(|D|)v\|^2
       \le C(\beta^{-1/5}+h^2s^2+\mathbb E_m\|K_h v\|^2).
$$
On the rest of the spectrum the norm of $G$ is at most
$m/s$. Indeed $|D_m|^2-|D|^2=m^2(1-|D|^2)\ge0$ since
the half overlap is a contraction. Normality proves (2).

## 2. A common diagonal for the two-tree terms

Let $b$ now denote the **smallest** chosen width in lattice
steps, $k$ the largest power of three at most $\beta^{1/128}$
and $u=b/k$. Use one common grid of $u$-children for the
whole list. For two tree tags and each width-$b$ parent $X$
write $g_{i,X}$ for the signed adjoint transport from its
root to the root of tag $i$. In $X$ the transport of tag $i$
factors as $g_{i,X}$ times the tree to the $b$-root. Define
$$
 \begin{aligned}
 N_{ij}&=v_i^T G C^{-1}v_j,\\
 N^0_{ij}
 &=a^4\sum_{\substack{X\\\text{meeting parents}}}
       \sum_{\substack{I\subset X\\\text{children}}}
       \sum_{\substack{x,y\in I\\\text{site pairs}}}
 f_i(ax)^T g_{i,X}
        [H_I(G)(x,y)\otimes 1_{\rm color}]
                         C^{-1}g_{j,X}^T f_j(ay).
 \end{aligned}                                                       \tag{3}
$$
Set $N^0_{ij}=0$ when either tag uses four or six runs.
$H_I$ is exactly the spin kernel of diagonal §1. The original
charge identity $G^T C=CG$ and $C^T=-C$ imply skew symmetry
also of $N^0$. Indeed each rotation is real and commutes
with charge, the partial trace retains the transposition
identity with site exchange, and all connectors are kept
on their respective sides. We obtain
$$
         \boxed{\displaystyle
  |N_{ij}|+|N^0_{ij}|\le C,\qquad
  \big(\mathbb E_m|N_{ij}-N^0_{ij}|^2\big)^{1/2}
                            \le C\ell^{21/2}\beta^{-1/64}.}          \tag{4}
$$

For the pointwise bounds use the counting norms, unitarity
of the connectors and contractivity of every $H_I$.
For the first class of pairs apply (2) to the non-tree
factor, on the adjoint side if needed. For a tree pair
restrict the two columns to any two parents and expand each
$g_{i,X}^T$ on the data in nine color matrix units. The
scalar coefficients have modulus at most one and can be
estimated after taking the absolute error, without any
independence hypothesis. Apply diagonal (2) to each resulting
pair of deterministic data, conjugating the first column and
putting $C^{-1}$ on the second. Each column has the additional
normalization $(ab)^2$ relative to that estimate. Sum over
the bounded number of meeting parent pairs. The off-diagonal
comparison is zero. On equal parents reassembly gives (3).

Consequently $N^0_{ij}$ vanishes identically if the two
supports have physical maximum-distance separation at least
$au$. At the same time
$$
                au=(ab)/k\le 3(ab)\,\beta^{-1/128}.
$$
The remaining equal-child spin matrix in (3) is still random.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
