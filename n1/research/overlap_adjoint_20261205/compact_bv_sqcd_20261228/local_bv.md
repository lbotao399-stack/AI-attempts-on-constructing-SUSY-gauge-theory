# The two local subtractions as a BV source change

This gives a canonical implementation of [the local construction](local_ward.md), including the derivative contacts produced by its use. It also identifies the sense in which the weighted equation is transported. Only the SU(2) estimates there give the size of this change. The algebra here works at any finite cutoff with the same source structure. We use the [BV signs (1)](bv.md) throughout.

## 1. Extra ordinary sources

Write $x_i$ for the odd markers $\alpha,\xi,\eta$. They are independent external coordinates of ghost number zero. Add one **even** formal coordinate $b_A$ for each centered bilinear in (2) of the local comparison, and $u$ for the identity. Use $A=(v,\lambda,\rho)$ with $\lambda<\rho$, and use index $0$ for $u$. Give even directions their full formal series before extracting repeated occurrences. The even square-zero tags in the estimates can just be used for multilinear polarizations afterwards.

A precise convention for the enlarged polynomial $Z^+(x,b,u)$ is to introduce a fresh odd column $\omega$ alongside $\vartheta+r+z$ **only in** $\Phi$ of local (1), then apply
$$
  e^u\exp\left(\sum_A b_A\sum_{a=1}^3
     \partial^L_{\omega_{v,\rho,a}}\partial^L_{\omega_{v,\lambda,a}}\right)
                                             \bigg|_{\omega=0}.      \tag{1}
$$
The evaluation at zero is **after** the operations. An increasing pair gives its ordered coefficient with a plus sign. The pair operators commute. The factorial of the exponential removes order multiplicity, also for several additions to the same $b_A$. There is no $\omega$ in the incidence factors.

For an interpretation on the original integral, replace $\Phi(\Psi;l)$ by the characteristic integral of [Words (2)](../overlap_occupied_words_dec24.md) times $\exp(-l^TC^{-1}l/2)$ with $l=\vartheta+r+z+\omega$. Thus every operation in (1) is a polynomial insertion or a scalar contraction at finite source order. This representation works at saturated ranks. It is after the corrected equation identity. If an equation or elementary incidence is to stay independently tagged, start with the original equation polynomial before that identity. For example with sources $\xi^T F D\lambda$ and $l^T\lambda$ the combined equation correction is $\exp(-\xi^TFDC^{-1}F^T\xi/2)$. The two elementary terms then give the factor $\exp(\xi^T F C^{-1}l)$ by fermion translation. To exclude just the equations hitting the additional centered letters multiply also by $\exp(-\xi^T F C^{-1}\omega)$. The two factors for the original physical and output centerings are obtained by keeping $r^TC^{-1}r/2$, $\vartheta^TC^{-1}r$ and $r^TC^{-1}z$ in the scalar exponent besides the full negative half form in $l$. This excludes the ordinary hits on (1). Differentiate **all** the chosen factors in a tagged history, using the original placement of a derivative on the measured data.

Let $y_A=b_A$, $y_0=u$. On this enlarged base take the substitution $T$ given by
$$
  x_i\longmapsto x_i,\qquad y_A\longmapsto y_A+G_A(x),\qquad
  G_A=\sum_{\alpha,\xi} c^A_{\alpha,\xi}\,\alpha\xi,\qquad
  G_0=-K .                                                        \tag{2}
$$
The sum applies to $A\ne0$ with the ordered $U_9,E$ pairs. Use the coefficients calculated on the original data in both directions. Expanding (1) after (2) and then restricting $y=0$ gives $Z_{\rm sub}$ exactly. The body of the change is the identity, its base Berezinian is one and the inverse uses $-G$. The order-four part of $K$ is included when used. Equivalently pull back the connected scalar series, since on the normalized scalar functional $T\log Z^+=\log(TZ^+)$ with formal expansion about the unit. The scalar subtraction takes place in the **connected** series.

## 2. Antifield transformation and derivative terms

Include the canonically paired coordinates $X_i^*=x_i^*$ even, $Y_A^*=y_A^*$ odd, and use the extra Laplacian
$$
           \Delta_{\rm src}
                =-\sum_i\partial^L_{x_i}\partial_{X_i^*}
                       +\sum_A\partial_{y_A}\partial^L_{Y_A^*}.
$$
This is a spectator sector with zero Hamiltonian. Extend (2) by
$$
     T Y_A^*=Y_A^*,\qquad
     T X_i^*=X_i^*+\sum_A Y_A^*\,\partial^L_{x_i}G_A.                \tag{3}
$$
The order of the two odd factors matters. In particular $(X_i^*,f(x,y))=-\partial^L_{x_i}f$, and $(Y_A^*\partial_i G_A,y_B)=\partial_i G_B$. These cancel on the transformed mixed pair. The two contributions in $(TX_i^*,TX_j^*)$ cancel by anticommutation of the derivatives in $x$. All other canonical brackets follow at once. Each transformed generator has zero $\Delta_{\rm src}$ since the corrections use only $x,Y^*$. The product rule then proves $\Delta_{\rm src} T=T\Delta_{\rm src}$ on the whole algebra. This is the volume-preserving cotangent lift in these signs. It is checked using [finite exterior polynomials](check_local_ward.py).

Here $G$ is **numerical**, independent of integrated variables, histories, ghost coordinates and antifields. Consequently this change commutes with $\Delta$ of BV (1), including the $c,z,\tau$ terms and any of the independent local ghosts of [the profile identity](profiles_bv.md). It also commutes with their sum with $\Delta_{\rm src}$. On a smooth weighted insertion $F$,
$$
    \Delta_{\rm tot}\,T(\rho e^H F)
                =T\big(\Delta_{\rm tot}(\rho e^H F)\big),\qquad
    \Delta_{\rm tot}=\Delta+\Delta_{\rm src}.                       \tag{4}
$$
In particular both the weighted master defect and the corresponding consistency equation transport with the separately specified insertions. If the same $G$ is defined using a coupling or profile parameter subsequently varied, its parameter derivatives must of course be included. Merely dropping (3) would spoil (4) on antifields.

For ordinary source derivatives on an antifield-independent series one has
$$
    \partial^L_{x_i}(TF)=T(\partial^L_{x_i}F)
                         +\sum_A(\partial^L_{x_i} G_A) T(\partial_{y_A}F).
                                                                    \tag{5}
$$
For example apply $\partial_\xi^L\partial_\alpha^L$ at zero to $\alpha\xi$. The $U_9,E$ derivatives produce the **plus** bilinear coefficient times the centered insertion and **minus** the $K$ coefficient times the identity in addition to the original derivatives. On disconnected source words (5) iterates, with all shuffles. It also differentiates the responses in the [fixed-field rule, section 4](sources.md#4-transport-of-the-defect-and-its-separately-marked-rows) wherever that inverse exists. A derivative at fixed $y$ and a derivative at fixed $Ty$ agree at first order at the origin and need not agree at higher order. This is one reason the microscopic and the subtracted Ward tests have to be recorded separately.

## 3. Scope of the transport

One can let (4) act on smooth insertions before the exterior evaluation and integration, or in distributions in the original link and field variables. For bounded Borel stencils apply the latter identity by transposition against smooth tests, differentiating the smooth coefficients of the weighted divergence. Products of separately differentiated discontinuous factors need their own definition. The local estimate uses undifferentiated Borel values with the held stencils in [the transfer proof](local_transfer.md). It does not assert a bound on such products.

Mark the physical rows and their Euler counterparts using the distinct addresses of [the source resolution](sources.md#5-independent-tags-and-an-exact-test-norm). Use the **same** numerical correction on the same sublist throughout a comparison. Equation (5) then specifies which new histories must be included for each transformed address, without requiring any sum over the other addresses. The finite change is invertible on the enlarged polynomial. Its inverse is not bounded independently of the cutoff on the original paired sources by [the clover example](local_covariance.md#2-the-leading-size-and-the-subtracted-answer). Neither the vanishing of a summed Ward test nor vanishing of a transformed address implies vanishing of every raw contact. Equations (4)–(5) transport the curved equation, with its actual $z$-linear breaking and $z^2$ closure terms. They give no exact SUSY of the cutoff law and require no auxiliary ghost integral.
