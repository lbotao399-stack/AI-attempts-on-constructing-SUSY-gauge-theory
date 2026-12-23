# Which three-gluino tensor survives an equation contact

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E07,
E10, E12 and E13 at D02–D04. Li Botao, human operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the physical sequence and law](wilson_equation_current_target_dec23.md).

## 1. Ordered coefficients

Use in order $k$ equations $D_W(m)\lambda$, $l$ ordinary
gluinos $\lambda$, $c$ original supercurrents $S_\nu$, $r$
original breakings $B$ and $n$ clovers $F_p$, with weights
including the physical volume element
$$
 a^{3/2},\qquad a^{5/2},\qquad a^{1/2}/g,\qquad
                a^{-1/2}/g,\qquad a^2/g .                          \tag{1}
$$
The equations, ordinary fields and explicit clovers are transported
back to the lower corner of their $b$-cell by the common adjoint
matrix $R_x$. Use the spin signs on odd rows. Components include
arbitrary spin indices and all three colors where present.
Use smooth compactly supported joint tests $\Phi$ of the physical
positions on the lift. The seam can be placed outside the finitely
many cells meeting the support and its one-step extension. This is
just a change of spin frame. All signs in a crossing representation
are retained.

Use the single equation–equation subtraction of
[ordered contacts (3)](wilson_critical_products_dec21.md).
First take
$$
                        k=l+c+3r .                                  \tag{2}
$$
For larger $k$ the coefficient is zero. At (2) every breaking
must supply its full cubic, since any linear choice leaves fewer
than $k$ slots. Expand the ordered monomials into exactly $k$
ordinary gluino slots in the original order. In every matching
to the equations substitute for each slot its column of $C^{-1}$
contacts, with the equation index **first**, inverse color metric,
transport of that equation row, and on-site delta. More precisely,
if $F$ is the list of equation covectors before $D_W$ and $G$ is
the ordered list of ordinary slots, the result for that monomial
is the product of its scalar coefficients with
$$
     (-1)^{k(k-1)/2}\det(FC^{-1}G^T)
                       \frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)} .
                                                                    \tag{3}
$$
This is the equation-first order. It follows by moving the partners
next to the successive equation rows, or by the polynomial identity
in ordered contacts (3) before any motion of the equations past
the breakings. No division by the configuration Pfaffian occurs
even when it vanishes.

An ordinary partner gives the mixed $C^{-1}$ contact with
the same inverse color metric, independently of the links by
$R_x R_x^T=1$. A current partner gives the clover in this
frame, with its original spin matrix
$\gamma^{\rho\sigma}\gamma_\nu$ for each increasing plane
$p=\rho\sigma$. Indeed the gamma sum on ordered planes with
coefficient $1/2$ is this sum on increasing planes.
The weights after evaluating each equation delta are
$$
 a^{3/2+5/2}=a^4,\qquad
 a^{3/2+1/2}/g=a^2/g,\qquad
 a^{9/2-1/2}g^2/(4g)=g a^4/4 .                                    \tag{4}
$$
The last one uses three separate equations. Their first two
positions are $x$, the third is a neighbor, as verified next.

## 2. Both ends of the Wilson derivative

Use $T_i=-{\rm i}\sigma_i/2$ with the Pauli matrices. In the
metric $-2\operatorname{tr}_{\mathbf2}(T_i T_j)=\delta_{ij}$ put
$J_i=\operatorname{ad}(T_i)$, so $(J_i)^j{}_k=\epsilon_{ikj}$
with $\epsilon_{123}=1$. Use $U_{x\leftarrow y}$ for the
one-link color transporter in the fundamental, using the inverse
when $y=x-\hat\mu$. The $x,y$ blocks of the two corresponding
derivatives in [Ward (19)](../stage30_20261124/wilson/ward/current_and_ward.md)
are
$$
  -\tfrac12(1-\gamma_\mu)J_i\operatorname{Ad}U_{x\leftarrow x+\hat\mu},
 \qquad
  +\tfrac12(1+\gamma_\mu)J_i\operatorname{Ad}U_{x\leftarrow x-\hat\mu}.
$$
For the second block the transported generator at the incoming
origin is $\operatorname{Ad}(U_{x-\hat\mu,\mu})T_i$.
Differentiating the inverse puts $-J_i$ on its left,
which cancels the minus in the hop. The reverse block gives an
equal Grassmann term by skewness after multiplying by $C$.
This cancels the $1/2$ in each displayed derivative. The left
factor $\gamma_\mu\lambda^i_x$ stays first.

For a fixed ordered partner assignment, move the three colors
into the corner frame using invariance of $\epsilon$.
The only extra rotation acts on the third slot and equals
$$
    R_x\operatorname{Ad}(U_{x\leftarrow y})R_y^T .                 \tag{5}
$$
This formula also defines the map between different corner frames.
One may use a dummy exterior column $\lambda$ in the corner frame
to display the ordered slot tensors. Each occurrence still has
its own column in (3) and its own position in $\Phi$. If both
neighbors use (5) equal to the identity and the equation positions
in the test have been identified with $x$, the tensor left by
one axis, after taking out $g a^4$, is exactly
$$
 \boxed{\displaystyle
   \frac12\sum_{\substack{i=1,2,3\\\text{orthonormal colors}}}
            \gamma_\mu\lambda^i
                 \left(\lambda^T C\gamma_\mu J_i\lambda\right).}    \tag{6}
$$
Indeed the sum in the bilinear is
$C[-(1-\gamma_\mu)+(1+\gamma_\mu)]J_i=2C\gamma_\mu J_i$.
The factor $1/4$ in (4) is included in (6). Here a single
$\mu$ is held fixed. This computation is made on the coefficient
tensor after the matching, with the alternating sum over partners
of the three slots. No point-split operator was set to zero.

## 3. The difference between one axis and four

Summing (6) on the four axes gives zero. The color antisymmetry
and the three odd slots symmetrize the three spin entries.
The sum has spin tensor
$$
 \sum_{\substack{\mu=0,1,2,3\\\text{Euclidean axes}}}
     (\gamma_\mu)^\alpha{}_{(\delta}
                        (C\gamma_\mu)_{\rho\sigma)}=0 .             \tag{7}
$$
Parentheses symmetrize the three input slots. Indeed this is
a $\operatorname{Spin}(4)$ intertwiner from the symmetric cube
of the Dirac spinor to that spinor, by invariance of the charge
form and the Euclidean metric. Writing dimensions of irreducibles
of the two $SU(2)$ factors in order, the spinor is
$(2,1)\oplus(1,2)$. Its symmetric cube has summands
$(4,1),(3,2),(2,3),(1,4)$ by taking respectively three,
two, one or zero positive Weyl entries. The symmetric powers
of the fundamental doublet are the irreducibles of dimensions
one greater than the powers. Neither target summand occurs.

For comparison use the original [spin matrices of the compact
calculation](../joint60_20261209/wilson/check_full_defect_compact_block.py),
blob **8d9ac14ac525e72f74c8f8d0f78ece7c300a42ec**, function
gamma_and_hopping. Thus $\gamma_0=\operatorname{diag}(1,1,-1,-1)$
and $C$ has off-diagonal blocks
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
and zero diagonal blocks. In output component one, the coefficient
of $\lambda^1_1\lambda^2_1\lambda^3_4$ in (6) for $\mu=0$ is
**two**. Here superscripts enumerate colors and subscripts are
spin coordinates. In fact $(C\gamma_0)_{14}=-1$, the two orders
of the bilinear contribute equally, and the leading color can
be either one or two, each contributing one after reordering.
By invertibility of the charge form this gives a nonzero
equation tensor. The equality (7) needs all four axes with the
same coefficient. It cannot be applied before evaluating (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
