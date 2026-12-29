# One extra spinor for the determinant and the heat kernel

Use [Heat action](heat_action.md). At every fixed finite heat length we can keep the action in the exponent with **entire** functions of the Wilson generator. This will allow arbitrary products of equations of the enlarged action in [the thermodynamic BV construction](heat_bv.md). There is a local rule for every insertion of the extra spinor and a contact in its reflection.

## 1. Block Gaussian and exact pushforward

On the real color spin space put $K=uH$, $E=\exp(2K)$, $J=J_{\rm spin}$ and $P=P_+$. Thus $C=-J\Gamma$, $J^2=-1$, $K^TJ=JK$ and $\operatorname{Tr}K=0$. Heat lengths commute with $H$ and are real scalars on the blocks. Beside the principal spinors $\eta$ and the independent contact fields $\chi$ introduce one copy $\xi$ of the principal odd column, with the same signed cuts and gauge action. Replace **both** the heavy determinant and the principal kinetic exponential by integration in $\xi$ with exponent
$$
 A=\frac12\begin{pmatrix}\eta\\\xi\end{pmatrix}^{T}
          \begin{pmatrix}
                -JP&iJ\\ iJ&J(1+E)
          \end{pmatrix}
          \begin{pmatrix}\eta\\\xi\end{pmatrix}.                    \tag{1}
$$
Keep the contact exponential $-\chi^TC\chi/2$, interaction $\mathcal Y(\eta+\chi)$ and bosonic weights unchanged. All integrations use increasing paired orientation, $\operatorname{Pf}J=1$ on each full spin-color site. The cross block in (1) is constant and invertible.

Writing $B=(1+E)^{-1}$, direct completion of the odd square gives
$$
 \begin{split}
       \int d\xi\ \exp A
         &=\operatorname{Pf}\big(J(1+E)\big)
                       \exp\big(\eta^T(-JP+JB)\eta/2\big)\\
         &=\mathcal C_u\exp\big(\eta^T CD_u\eta/2\big).              \tag{2}
 \end{split}
$$
In fact $2B=1-\tanh K$. The determinant of $1+E$ is that of $2\cosh K$ since $\operatorname{Tr}K=0$. The Pfaffian has the positive branch by deforming $K$ to zero in the real quaternionic class. Conditional on $\eta$ the mean and centered two-point function of $\xi$ are
$$
                      -i B\eta,\qquad -B J^{-1}.                    \tag{3}
$$
A positive skew exponent has two-point matrix minus the inverse in this convention. Equation (3) explains why ordinary products of insertions need contractions after eliminating the extra field.

## 2. A local rule that does not use the inverse in (3)

Here the integration includes $\eta$. Keep fixed all links, scalars, $\chi$ and external sources. In an inserted word first move the $\xi$ entries to the left in field order, with the exterior sign. For a remaining polynomial $F$ independent of $\xi$ set
$$
 \begin{split}
   R_i &=-i(P\eta)_i+i\sum_j(J^{-1})_{ij}\partial^L_{\eta_j},\\
   \mathcal R_0(\xi_{i_1}\cdots\xi_{i_k} F)&=R_{i_1}\cdots R_{i_k} F,\\
   \mathcal R(F_{\rm all})&=e^{-\mathcal Y}\mathcal R_0(
                                      e^{\mathcal Y} F_{\rm all}) .
 \end{split}                                                       \tag{4}
$$
These are on-site operations, including differentiation of the interacting polynomial at a marked site. For any inserted word, integrating it in (1) with the other factors gives the original physical integral of its reduction $\mathcal R$.

Indeed $\partial_\eta^L A=-JP\eta+iJ\xi$. Use integration by parts on $\eta$ to move the derivative to the entire remaining word, starting with the leftmost $\xi$. With $k-1$ further $\xi$'s on its left the operator on the physical polynomial contributes a sign $(-1)^{k-1}$. Iteration gives the reversed list of $R$'s with the reversal sign. The $R_i$ anticommute since $J^{-1}P^T$ is skew, giving (4) after (2). One can apply this argument to $e^{\mathcal Y}F_{\rm all}$ with the contact exponential outside. It neither uses the inverse of an interacting spin matrix nor needs any bound on $B$.

Equivalently $\mathcal R_0$ replaces $\xi$ by $-iP\eta$, keeps $\eta,\chi$, and sums all disjoint pairs before that substitution, with the usual exterior permutation signs. The sole nonzero pair tensors, before skew completion, are
$$
       T_{\xi_i,\eta_j}=i(J^{-1})_{ij},\qquad
       T_{\xi_i,\xi_j}=(J^{-1}P)_{ij}.                             \tag{5}
$$
These are the derivatives in (4) hitting a remaining letter. Thus $\mathcal R$ factors multiplicatively over **disjoint sites**, is the identity on physical insertions, and in general does not commute with multiplying a physical insertion at a shared site. For example the contact in $\mathcal R(\xi_i\eta_j)$ relative to $\mathcal R(\xi_i)\eta_j$ is $i(J^{-1})_{ij}$. The physical $\chi$ reductions of Heat action (6) are still applied with the interaction.

## 3. Reflection with the contact

Use the time frame of [Plane (3)](../overlap_gram_plane_dec25.md), with $S=C\gamma_4$ and site reflection understood. It has real $S$, $S^2=1$, $SJS^T=J$, $SPS^{-1}=1-P$. The physical antilinear reversing reflection uses $S$ on $\eta$ and $\chi$. Define $\Theta_0$ by this same rule on physical entries and by
$$
                         \Theta_0 \xi=S(\xi+i\eta).
$$
For a skew matrix $L$ let $\mathcal T_L$ sum disjoint contractions of $\xi$ with $\xi$ with matrix $L$, keeping the other letters. This is the exponential of $\sum_{ij}L_{ij}\partial^L_{\xi_j}\partial^L_{\xi_i}/2$. The extended reflection is
$$
                   \Theta_{\rm ext}=\Theta_0\mathcal T_J .          \tag{6}
$$
The matrix in the contraction includes the site delta and identities on color. This is an antilinear involution. Indeed $\Theta_0^2=1$ and conjugating $\mathcal T_J$ by $\Theta_0$ gives $\mathcal T_{-J}$ by reversal and $SJS^T=J$. It has the ordinary reversing product law on disjoint site sets. There is an extra contraction on a shared site.

We claim $\mathcal R\Theta_{\rm ext}=\Theta\mathcal R$. First use $\mathcal R_0$. On a single $\xi$ the two sides give $iS(1-P)\eta$. On the mixed $\xi,\eta$ tensor reversing the pair gives $-i J^{-1}$. On the $\xi,\xi$ tensor the reversed contraction from the two images under $\Theta_0$ is
$$
       -S(J^{-1}P-2J^{-1})S^T=J^{-1}(1+P).
$$
Adding $J$ from (6) gives $J^{-1}P$. The other pairs vanish on both sides. Since the expansions are sums over disjoint contractions, the single and pair identities prove intertwining on the exterior algebra. The physical $\mathcal Y$ is reflection invariant and independent of $\xi$, giving the assertion for (4). For another axis rotate the spin frame as in [Positivity](heat_positive.md).

Consequently on the full positive open half
$$
   \omega_{\rm ext}((\Theta_{\rm ext}F)G)
                =\omega((\Theta\mathcal R F)\mathcal R G).           \tag{7}
$$
This identity supplies the reflected Hilbert space isometrically, with the same time shift and no additional states from $\xi$. It is a statement for the specified contact convention. Dropping $\mathcal T_J$ on arbitrary words would already spoil the two-letter check. Physical reflection itself is unchanged.

The identities hold at finite volume and on every common local limit of [Local limit](heat_local.md), by (4) and its finite polynomial cost. In particular they apply in the presence of confining SQCD interactions at arbitrary finite gauge and Yukawa couplings. [The checks](check_heat_lift.py) compare the skew matrices, insertions, contacts and reflections, including external words sharing sites.
