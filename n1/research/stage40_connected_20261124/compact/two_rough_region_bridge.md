# Two actual rough regions after the nonlinear gauge integral

**24 November 2026. Author: GPT-6 Astra Pro, compact-complement agent.
Operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This theorem supplies separation decay for the actual normalized scalar
two-region difference left open by the preceding packet. It is at positive
coupling, with the full fine Pfaffian and all compact configurations in
the two designated rough regions. The coarse field is identity and
\(|m|\le1/2592\). The scalar coefficient is the positive lifted
fine-integrated coefficient before the retained Majorana integration.
The all-order marked connected expansion is a separate next step.

The inputs are the exact positive local action decomposition and
[nonlinear cut partition theorem](../../stage40_20261124/compact/nonlinear_cut_partition.md),
and the proved
[weighted good covariance](../quartic/weighted_good_covariance.md).
Use exactly their coupling restrictions

\[
0<g\le1/81,\qquad
28\cdot10^6\cdot480^3g^{7/8}\le1/13632,\qquad
g^2A_2\le1/13632.                                             \tag{1}
\]

Here \(A_2\) is the earlier explicit logarithmic fine-Pfaffian Hessian
constant. All distances below are the actual periodic fine-lattice
Manhattan distances. A link's anchor is its initial fine vertex.

## 1. One common exterior and four exact integrals

Let \(D_1,D_2\) be nonempty unions of whole coarse cells, with
maximum-coordinate coarse distance at least two. No positive scalar
action atom and no fine hopping meets both regions. Let
\(G=(D_1\cup D_2)^c\), and let \(J_i\) be the one-cell collar of
\(D_i\), including the region itself. Thus
\(|J_i|\le81|D_i|\). When used in a distance, \(J_i\) denotes all
fine sites in those collar cells. Write
\[
d_{12}=\operatorname{dist}(J_1,J_2).
\]

Use the cut action on \(G\), the exact Haar Jacobians, the full regional
Dirichlet fine Pfaffian, and the original product balls
\(|u_e|\le g^{7/8}\). After its actual scalar normalization this defines
the probability measure \(\nu_G\). Its covariance is the one in the
weighted good theorem; no arbitrary rough boundary is conditioned on.

Every removed positive scalar atom meets exactly one \(D_i\). Sum all
such atoms, including the internal atoms of that region but excluding
its on-site confinement, into \(T_i(U_G,U_{D_i})\). Then the complete
gauge action is exactly

\[
S_W+\sum_aV_{g,a}
=S_{g,G}^{\rm cut}
+\sum_{i=1}^2\left[
\frac1{1704}\sum_{e\ {\rm in}\ D_i}\|1-U_e\|^2+T_i
\right],\qquad T_i\ge0.                                      \tag{2}
\]

Each \(T_i\) is supported in \(J_i\). Its dependence on compact fields
inside \(D_i\) is exact.

Denote the complete regional positive Pfaffians by
\(\mathcal W_G,\mathcal W_{D_i},\mathcal W_{G\cup D_i}\), with the
original orientations. Define the actual single-region interface
and its vacuum-normalized version by

\[
I_i(U)=
\frac{\mathcal W_{G\cup D_i}(U)}
     {\mathcal W_G(U_G)\mathcal W_{D_i}(U_{D_i})},
\qquad \widehat I_i(U)=\frac{I_i(U)}{I_i(1)}.
\tag{3}
\]

The full cut interface likewise has
\[
I_{12}(U)=
\frac{\mathcal W_{\rm full}(U)}
 {\mathcal W_G(U_G)\mathcal W_{D_1}(U_{D_1})
                    \mathcal W_{D_2}(U_{D_2})},
\qquad
\widehat I_{12}=\frac{I_{12}(U)}{I_{12}(1)}.
\]
All these scalar factors are positive, by the complete accretive
fine-matrix interpolation. Set
\[
R_{12}(U)=\frac{\widehat I_{12}(U)}
                    {\widehat I_1(U)\widehat I_2(U)}.          \tag{4}
\]
This factor is retained; it is not set to one.

The on-site integral \(Z_{D_i}^{\rm site}\) is the same as in the
nonlinear cut theorem: on-site confinement and
\(\mathcal W_{D_i}(U)/\mathcal W_{D_i}(1)\), integrated over all good
balls in \(D_i\). For each \(i\), let \(b\) mean that every cell in
\(D_i\) is bad, and let \(g\) mean that all of it is good. Define

\[
f_i^\epsilon(U_G)=
\frac1{Z_{D_i}^{\rm site}}
\int_{D_i,\epsilon}\prod_{e\ {\rm in}\ D_i}dU_e\,
e^{-\sum_{e\in D_i}\|1-U_e\|^2/(1704g^2)}
\frac{\mathcal W_{D_i}(U)}{\mathcal W_{D_i}(1)}
e^{-T_i/g^2}\widehat I_i(U),\qquad \epsilon=b,g.                \tag{5}
\]

In expressions containing \(R_{12}\), the notation
\(\mathbb E_{\nu_G}[f_1^\epsilon f_2^\eta R_{12}]\) means the
full pair of integrals in (5), with \(R_{12}\) evaluated on their
actual integration variables. It does not pull \(R_{12}\) outside
those integrals. Call that expression \(Q_{\epsilon\eta}\).
Thus, with the same exact common prefactor,

\[
Z_{\epsilon\eta}
=Z_G^{\rm cut}Z_{D_1}^{\rm site}Z_{D_2}^{\rm site}
                              Q_{\epsilon\eta}.              \tag{6}
\]

In particular \(Z_{gg}=Z_{\rm GOOD}\), \(Z_{bb}=M_{D_1\cup D_2}\),
\(Z_{bg}=M_{D_1}\), and \(Z_{gb}=M_{D_2}\), where all unspecified
cells are good. The desired connected difference is exactly

\[
\frac{M_{D_1\cup D_2}}{Z_{\rm GOOD}}
-\frac{M_{D_1}M_{D_2}}{Z_{\rm GOOD}^2}
=\frac{Q_{bb}Q_{gg}-Q_{bg}Q_{gb}}{Q_{gg}^2}.                 \tag{7}
\]

## 2. Bounded rough insertions, with their rare factors retained

Put
\[
B=426\sqrt{213}\,\pi^{13/2}e^{5/9088},\qquad
\mathcal A_i=25920^{972|J_i|},
\]
\[
p_i=
\left[
25920^{486}B^{244}
e^{-g^{-1/4}/(3408\pi^2)}
\right]^{|D_i|}.                                             \tag{8}
\]
The kernel denominator is already included in \(T_i\).
The exact interface comparison, nonnegativity of \(T_i\), the
on-site compact Gaussian bound and the cube lower normalization from
the preceding packet prove

\[
0\le f_i^g\le \mathcal A_i,\qquad 0\le f_i^b\le \mathcal A_i p_i.                \tag{9}
\]

These are bounds on the integrated insertions as functions of their
good exterior. They do not assert a small conditional bad probability
under the full rough-boundary law.

For their derivatives keep
\[
M=2592,\qquad\lambda=(512\cdot2592)^{-1},
\]
and define the explicit positive quantity
\[
C_g=\frac{10^6}{g}
       +g e^{2\lambda}\bigl(48M+6144M^2\bigr).                \tag{10}
\]
For \(p_i^g=1,\ p_i^b=p_i\), the complete three-vector derivative
in \(\phi_e=u_e/g\) obeys

\[
\boxed{
\|\nabla_{\phi_e}f_i^\epsilon\|
\le \mathcal A_i p_i^\epsilon C_g
             e^{-2\lambda\operatorname{dist}(e,J_i)}.}       \tag{11}
\]

Here is a direct all-compact verification. Every scalar squared chord
in the positive decomposition has a real one-link unit-direction
derivative bounded by four. In forest gauge every averaged path has
three remaining link factors. The exact normalized potential therefore
has one-link derivative at most twelve, because
\(\|dM\|\le3/2\), \(|dq|\le\|dM\|\), and
\(|g^2d\log Z(4|M|/g^2)|\le4\|dM\|\). This remains valid when
\(M=0\), by its smooth even denominator.

Replacing the old scalar coefficient majorants by these derivative
majorants gives per anchor cell
\[
\frac{1059664}{213}<5000.
\]
At most 81 anchor cells can contain a given link. Thus every complete
unit-direction derivative of \(T_i\) is bounded by \(10^6\), and
its \(\phi\)-derivative after division by \(g^2\) is bounded by
\(10^6/g\), supported in \(J_i\).

For the fine logarithm in (3), outside its crossing collar use the
resolvent identity between the single-restored and cut matrices.
Their inverse blocks are bounded by \(4M e^{-\lambda\operatorname{dist}}\),
and their crossing-hopping difference has norm at most eight.
Both inverse factors connect the derivative link to \(J_i\).
The complete derivative trace has rank at most 24 and hopping derivative
norm at most four. Its bound is therefore \(6144M^2\) times the
two inverse decay factors with their constants already counted.
The direct crossing derivative costs at most \(48M\).
Replacing endpoint distance by initial-vertex distance costs
\(e^{2\lambda}\); rescaling to \(\phi\) costs \(g\).
This proves the second term of (10). Differentiate under the positive
compact integrals in (5), apply these logarithmic derivative bounds,
and retain the factors in (9). Equation (11) follows.

## 3. The exact fine-Pfaffian coupling between the regions

Delete both complete crossing-hopping matrices, calling them
\(A_1^{\rm hop},A_2^{\rm hop}\). On the complete fine spinor space use
\[
L(t_1,t_2)=L^{\rm cut}+t_1A_1^{\rm hop}+t_2A_2^{\rm hop},
\qquad 0\le t_1,t_2\le1.                                    \tag{12}
\]
The symbols \(A_i^{\rm hop}\) are hopping matrices, distinct from the
positive scalar bounds \(\mathcal A_i\) in (8). Every internal forest edge and
every full cell average remains unchanged. The original cell proof
gives \(\|L(t)^{-1}\|\le M\) for every \(t\). Weakening the other
Wilson hoppings with their full endpoint diagonals preserves positivity
of their real edge energy. The same exponential inverse-block bound
also holds uniformly in \(t\).

Each crossing matrix has norm at most eight, is supported in \(J_i\),
and has rank at most \(972|J_i|\). The exact mixed derivative is
\[
\partial_{t_1}\partial_{t_2}\log
          \frac{\operatorname{Pf}(CL(t))}{\operatorname{Pf}C}
=-\frac12\operatorname{Tr}
       [L(t)^{-1}A_1^{\rm hop}L(t)^{-1}A_2^{\rm hop}].
\tag{13}
\]
The nonsingular real interpolation fixes its logarithm and positive phase.

Twice integrating (13) gives the logarithm of the unnormalized
two-region interface ratio. Subtracting the corresponding vacuum
logarithm gives exactly \(\log R_{12}\). Define
\[
B_f=497664M^2,\qquad \ell=\min(|J_1|,|J_2|),\qquad
K_f=1944\,\ell\log25920 .
\]
The two inverse blocks in (13) and the trace rank give
\[
\frac12\cdot972\cdot8^2\cdot(4M)^2
       =497664M^2.
\]
The vacuum subtraction doubles this bound. Independently, two
complete interface comparisons in either order, followed by the
same vacuum subtraction, give the global collar bound. Hence
\[
\boxed{
|\log R_{12}|
\le\min\left\{
2B_f\ell e^{-2\lambda d_{12}},\ K_f
\right\}.}                                                  \tag{14}
\]
In particular
\[
|R_{12}-1|
\le2B_f\ell e^{-2\lambda d_{12}}e^{K_f},
\qquad 0<R_{12}\le e^{K_f}.                                  \tag{15}
\]
All of (14)–(15) are uniform in the actual rough integration variables.

## 4. A four-partition determinant is a good-measure covariance

First replace \(R_{12}\) by one only for an algebraic comparison,
and write \(q_{\epsilon\eta}=\mathbb E_{\nu_G}
[f_1^\epsilon f_2^\eta]\). Let \(x,y\) be two independent samples
from that same good measure. Define the two ordinary observables
\[
a(x,y)=f_1^b(x)f_1^g(y),\qquad
b(x,y)=f_2^b(x)f_2^g(y)-f_2^g(x)f_2^b(y).
\]
The second has expectation zero. Direct expansion, with no
factorization of a coupled good measure, gives
\[
q_{bb}q_{gg}-q_{bg}q_{gb}
        =\operatorname{Cov}_{\nu_G\otimes\nu_G}(a,b).         \tag{16}
\]

Use the actual weighted covariance theorem on each independent copy.
Its coefficient is 13632 and its exponent is
\(\alpha=1/6979584000\). Put
\[
\beta=\alpha/2,\qquad
S_\lambda=\left(\frac{1+e^{-\lambda}}{1-e^{-\lambda}}\right)^4,
\qquad K_{\rm cov}=13632\cdot324^2 S_\lambda^2.                \tag{17}
\]
For either collar, summing link anchors gives
\[
\sum_e e^{-(2\lambda-\beta)\operatorname{dist}(e,J_i)}
\le324|J_i|S_\lambda,
\]
because a coarse cell has 81 fine sites, at most four oriented link
anchors occur per fine site, and \(2\lambda-\beta\ge\lambda\).
The triangle inequality for the three connecting distances then
proves
\[
\sum_{e,e'}e^{-\alpha\operatorname{dist}(e,e')}
 e^{-2\lambda\operatorname{dist}(e,J_1)}
 e^{-2\lambda\operatorname{dist}(e',J_2)}
\le324^2|J_1||J_2|S_\lambda^2e^{-\beta d_{12}}.
\]

In (16), either copy derivative of \(a\) is bounded by
\(\mathcal A_1^2p_1C_g e^{-2\lambda\operatorname{dist}(e,J_1)}\).
Either copy derivative of \(b\) is bounded by twice the analogous
quantity for region two. There are exactly two copies. Therefore
\[
|q_{bb}q_{gg}-q_{bg}q_{gb}|
\le4K_{\rm cov}C_g^2|J_1||J_2|
       \mathcal A_1^2\mathcal A_2^2p_1p_2e^{-\beta d_{12}}.                    \tag{18}
\]

Now restore \(R_{12}\) in every integral. For each product of two
partitions, use
\[
|Q_1Q_2-q_1q_2|
\le|Q_1-q_1|\,|Q_2|+|q_1|\,|Q_2-q_2|.
\]
Equations (9) and (15), on the actual double compact integrals,
then give the full error in the determinant:
\[
\left|Q_{bb}Q_{gg}-Q_{bg}Q_{gb}
       -(q_{bb}q_{gg}-q_{bg}q_{gb})\right|
\le8B_f\ell\, e^{2K_f}\mathcal A_1^2\mathcal A_2^2p_1p_2
                                      e^{-2\lambda d_{12}}. \tag{19}
\]

## 5. The same exact denominator and the final spatial bound

Let \(J=J_1\cup J_2\). The nonlinear cut theorem, applied to the
whole union, gives
\[
Q_{gg}\ge
 \exp[-(62366400+972\log25920)|J|].                           \tag{20}
\]
The regional on-site factors split because there are no direct
hoppings between \(D_1,D_2\). Thus this is exactly the denominator
in (7), not an independent extensive lower bound.

Combining (7), (18)–(20) proves the explicit actual compact estimate
\[
\boxed{\begin{split}
\left|\frac{M_{D_1\cup D_2}}{Z_{\rm GOOD}}
       -\frac{M_{D_1}M_{D_2}}{Z_{\rm GOOD}^2}\right|
 \le{}&
 e^{2(62366400+972\log25920)|J|}
 \mathcal A_1^2\mathcal A_2^2p_1p_2\\
 &\times\left[
4K_{\rm cov}C_g^2|J_1||J_2|e^{-\beta d_{12}}
+8B_f\ell e^{2K_f}e^{-2\lambda d_{12}}
\right].
\end{split}}                                                \tag{21}
\]

Every factor has been defined explicitly before use. The constants
are independent of volume and the regions' geometry. Only a
polynomial loss in \(1/g\) occurs outside the rare factors.
In particular it is a true spatial bound after the complete nonlinear
gauge integral, retaining the two complete compact rough integrals.

A convenient per-cell form follows by setting
\[
\begin{split}
K_{\rm pair}(g)&=4K_{\rm cov}C_g^2\,81^2+8B_f\,81,\\
p_{\rm pair}(g)&=\exp\left[
-\frac{g^{-1/4}}{3408\pi^2}
+10103356800+472878\log25920+244\log B
+1+\frac12\log K_{\rm pair}(g)\right].
\end{split}                                                 \tag{22}
\]
Use \(|J_i|\le81|D_i|\), \(\ell\le(|J_1|+|J_2|)/2\),
\(|D_1||D_2|\le e^{|D_1|+|D_2|}\), and
\(|D_1|+|D_2|\ge2\). Equation (21) yields
\[
\boxed{
\left|\frac{M_{D_1\cup D_2}}{Z_{\rm GOOD}}
       -\frac{M_{D_1}M_{D_2}}{Z_{\rm GOOD}^2}\right|
\le p_{\rm pair}(g)^{|D_1|+|D_2|}
                       e^{-d_{12}/13959168000}.}             \tag{23}
\]
The explicit \(p_{\rm pair}(g)\) tends to zero as \(g\) tends to zero.
No assertion that the restrictions (1) alone make it small is needed.

## 6. What remains for the joint connected complement

Equation (23) is the first actual compact pair estimate, not a full
polymer logarithm. It does not supply the tree bound for all connected
orders. The full marked boundary density and multicut fine-inverse
chains are controlled in the extraction packet, but must still be
combined with those higher good-measure cumulants, using the same
denominator and the original positive source radii.

Curved saddle compensation is being established in the reference packet.
Its inherited cut gaps and mixed-Hessian row bounds must be inserted
before extending this theorem's declared coarse-field domain. The
later interacting input class also remains a separate checked hypothesis.
No C12 completion is inferred from the scalar pair theorem alone.
