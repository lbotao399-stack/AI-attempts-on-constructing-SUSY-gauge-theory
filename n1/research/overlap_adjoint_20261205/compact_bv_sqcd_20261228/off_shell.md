# Off-shell global SUSY ghosts on the actual weighted integral

The algebraic spin partners $X_\eta$ in [Regulator](regulator.md) implement a Yukawa prescription. Here we also add the bosonic auxiliaries which remove the open spinor square. These are two different operations. The bosonic fields are normalized Gaussian variables at every cutoff. We obtain an exact pushforward of **both** the antifield density and its master defect, an identity expressing the new auxiliary defect in terms of the old action response, and strict off-shell closure for the classical continuum theory. No inverse Pfaffian or local logarithm of the collar is needed.

Use the left derivatives, odd bracket, Haar reference and positive exponent of [BV (1)–(2)](bv.md#1-conventions-density-and-gauge-sector). The finite statement applies to the pure compact theory and the real-module model with any of the indicated scalar interactions. Include gauge, SUSY and translation ghosts and the profile option of [Profiles](profiles_bv.md). Flavor ghosts are outside this particular lift.

## 1. Extra fields and table

Write $\eta=(\lambda,\psi)$ for the principal spinors, with their even antifields $\theta=\eta^*$. Write $\rho$ for the entire weight without rigid and gauge antifields. Let
$$
              E_i=\partial^L_{\eta_i} S_{\rm spin},\qquad
              K_{ij}=\partial^L_{\eta_j} E_i .
$$
Then $\partial^L_{\eta_i}\rho=E_i\rho$ and $K$ is the principal-principal block of the skew spin Hessian. $E$ uses the full spin action and in general contains the independent $X_\eta$ columns. These are actual polynomials on the supported band, also where the empty Berezin coefficient vanishes.

Add a real adjoint $B$ and two conjugate complex auxiliary columns $F_\pm$ in the real matter basis at each site. In this note $F_\pm$ are auxiliaries with a chirality index, and a curvature always has spacetime indices or appears in $\gamma(F)$. Put
$$
  b=(B,F_+,F_-),\qquad
  G_b=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad
  d\gamma(b)=d b_{\rm norm}\,\exp[-b^T G_b^{-1} b/2],
$$
where $d b_{\rm norm}$ uses $(2\pi)^{-1/2}$ per real and $\pi^{-1}$ per complex coordinate. Thus the exponent is $-\|B\|^2/2-\|F_+\|^2$ summed over all sites. Derivatives use the two Wirtinger columns, i.e. a complex change from real coordinates with the induced dual antifield change. Pairings and variations are extended bilinearly from the real contour. Omit missing matter blocks.

With $h=\Gamma z$, $b_\sigma=-i\sigma\sqrt2$ as in [Matter BV](matter_bv.md), define a ghost-linear map $T=T(z)$ at every site,
$$
  (T b)_\lambda=2h B,\qquad
  P_\sigma(T b)_\psi=2i b_\sigma z_\sigma F_\sigma .
$$
The letter $b_\sigma$ is a numerical coefficient. Direct multiplication gives
$$
             T G_b T^T =
             \operatorname{diag}\{4hh^T,-8(z_+z_-^T+z_-z_+^T)\}=M .    \tag{1}
$$
There are color identities and no off-site entries. The real independent site fields have periodic continuation. $T$ takes them into the spin lift of $z$, and $G_b T^T$ applied to a spin column has periodic continuation.

Keep the original $Q$ of the lattice on every field except the principal spinors and use
$$
       \boxed{\qquad  Q_{\rm off}\eta=Q\eta+T b,\qquad
                       Q_{\rm off} b=G_b T^T E .\qquad}               \tag{2}
$$
Extend the other rows by $s_g b=c_R b$ and $P_\tau b=\tau^\nu\nabla_\nu^c b$ in each representation. Gauge covariance of $E$ uses the real orthogonal action on the principal variables. The auxiliary $P_\tau$ has zero trace and the gauge row has zero divergence. For local $\tau$ the Gaussian exponent itself need not be invariant under $P_\tau$. Its variation must be retained. Let $s_{\rm off}$ be the combined table with the same ghost variations as the original. On the enlarged odd cotangent space take only the **linear** antifield function
$$
          H_{\rm off}=\sum_i(-1)^{p_i} q_i^*s_{\rm off}q^i
$$
including the new pairs. This is an off-shell field presentation at finite spacing. At finite spacing $s_{\rm off}^2$ can be nonzero.

## 2. Exact transfer of the whole weighted equation

Let $\pi_*$ set $b^*=0$ and integrate over the above real contour with $d b_{\rm norm}$. Write $\gamma_0$ for the Gaussian exponential. The measure used for $\Delta_{\rm off}$ includes the **flat** normalized auxiliary coordinate measure. The Gaussian belongs to the density. Then
$$
 \begin{aligned}
       \pi_*(\rho\,\gamma_0 e^{H_{\rm off}})
                         &=\rho e^{H_1+\theta^T M\theta/2},\\
       \pi_*\Delta_{\rm off}(\rho\,\gamma_0 e^{H_{\rm off}})
                         &=\Delta(\rho e^{H_1+\theta^T M\theta/2}).
 \end{aligned}                                                          \tag{3}
$$
Here $H_1$ is the old on-shell linear lift. The first identity follows because the extra exponent on this slice is $-\theta^TT b$. Gaussian integration with a formal linear source gives (1), including the plus sign. The second is ordinary integration by parts in all added coordinates, since the added $\Delta$ term is a sum of total derivatives on that slice. Every coefficient is a polynomial times the Gaussian. All remaining coordinates and dual sources, including profiles, commute in the graded sense with this integration. This proves (3) for the unnormalized density. Multiplying **before** applying the identity by any polynomial in the extended variables gives the corresponding transfer with its derivative contacts. For insertions depending on $b$, the first-line rule uses the Gaussian with mean $-G_b T^T\theta$ and covariance $G_b$.

In particular (3) holds over the entire compact support, with arbitrary unintegrated spin rows. It does not assert a pointwise master equation away from a defect. In the enlarged variables the literal weighted defect is especially simple:
$$
  \Delta_{\rm off}(\rho\gamma_0 e^{H_{\rm off}})
    =e^{H_{\rm off}}\left\{
       (s_{\rm off}+\operatorname{div}s_{\rm off})(\rho\gamma_0)
           -\rho\gamma_0\sum_i q_i^*s_{\rm off}^2 q^i\right\}.        \tag{4}
$$
This is (2) of BV on the extended coordinates. The scalar SUSY part of (4) is **unchanged** up to $\gamma_0$ since
$$
             Q_{\rm off}(\rho\gamma_0)=(Q\rho)\gamma_0 .
$$
The additional spin variation is $(T b)^T E\,\rho\gamma_0$, and the auxiliary one is its negative. Both extra self-derivatives in the divergence are zero. Thus the new variables have not silently changed the action breaking of the chosen compact integral.

## 3. Where the old equation contacts went

Use a single spin profile, setting $\tau=0$ after taking the combined square. Suppress the gauge piece canceled by equivariance. One has
$$
 \begin{aligned}
 Q_{\rm off}^2 \eta&=Q^2\eta+M E,\\
 Q_{\rm off}^2 f&=Q^2 f\qquad(f=U,\phi,\bar\phi,X_\eta),\\
 \rho\,(Q_{\rm off}^2+2P_{v(z)}) b
      &=-G_b T^T(\partial_\eta^L-E)(Q\rho)
           +\rho\,[\,G_b T^T K T+2P_{v(z)}\,]b .                       \tag{5}
 \end{aligned}
$$
The first two lines follow from the absence of principal spinors in $Q\eta$ and
$$
                 T^T\partial_\eta^L(Q f)=0
$$
on every old column. For a link this is the identity $z^T C\gamma_\mu\Gamma z=0$ at each varied endpoint. For a scalar it is $z^T C P_\sigma z=0$. For the last line anticommute $\partial^L_{\eta_i}$ with the old odd variation. Explicitly
$$
    \partial^L_{\eta_i}(Q\rho)
       =\{\partial^L_{\eta_i},Q\}\rho-(Q E_i)\rho+E_i Q\rho .
$$
The anticommutator term is killed after the indicated projection. The extra variation of $E$ in (2) is $K T b$. This proves (5), even at a collar zero. The product $E(Q\rho)$ uses this order. The formula gives a way of testing the new row using separately marked old insertions. In particular at nonzero spacing the operator $G_b T^T K T$ is generally different from a central translation. Replacing the overlap by a continuum derivative in this term would erase part of the defect.

## 4. Strict classical closure for the interacting continuum fields

Use the classical action and ordinary translation presentation of [Matter BV (1)–(6)](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation), adding the same local Gaussian exponent. In (2) now use the full variational spin equation $E=\partial_\eta^L S_0$. Keep $s c=c^2+\tau\partial c+2v^\mu A_\mu$ and the other classical ghost equations there. For constant $z,\tau$ the classical result is
$$
     s_{\rm off}^2=0,\qquad
     s_{\rm off}\left(S_0-\tfrac12\int b^T G_b^{-1}b\right)=0,\qquad
      (S_{\rm cl,off},S_{\rm cl,off})=0,                              \tag{6}
$$
where $S_{\rm cl,off}$ is this exponent plus $H_{\rm off}$. This includes an invariant superpotential in the class of Matter BV. These are off-shell equations modulo total derivatives.

Here are the checks beyond the on-shell calculation. The first two lines of (5) give the old corrected square. The projected $Q E$ term vanishes since $Q S_0=0$ as an integrated local functional and $T^T\partial_\eta^L Q=0$ on the field variations. Equivalently differentiate the integrated identity against a compactly supported spin variation, and use the same anticommutator as in section 3 with variational derivatives. The classical principal spin Hessian has derivative part $C\slashed\nabla/2$ and algebraic blocks proportional to $C P_\sigma$ times a symmetric color matrix. Every algebraic block between two $T$ columns vanishes, since the two spinors on any one chirality are proportional to $z_\sigma$ and $z_\sigma^T C z_\sigma=0$. The differential gives
$$
                  G_b T^T K T b=-2v^\mu\nabla_\mu b .                  \tag{7}
$$
In the real adjoint block use $h^T C\gamma_\mu h=-v_\mu$. In the complex blocks the product of the two coefficients is $-8$, and $z_\pm^TC\gamma_\mu z_\mp=v_\mu/2$. The kinetic half and the exchange matrix in $G_b$ give the result. The gauge and translation ghost terms cancel (7) exactly. Also $Q_{\rm off} A=QA$ leaves the ghost square unchanged. The Gaussian cancellation in section 2 proves invariance. Formula (6) now follows from (2) of BV. This is a classical interacting identity and makes no infinite-dimensional divergence assumption.

In particular (2) uses **shifted** auxiliaries with independent centered Gaussians. Their transformations contain the full spin equations. This differs in appearance from a table using an auxiliary shifted into the moment or superpotential, and explains the simultaneous presence of $D$ and a new real $B$.


## 5. Eliminating equation insertions even with auxiliary antifields

One can also retain arbitrary powers of the odd auxiliary antifields $b^*$ when evaluating the source functional. First take the rigid spin mark with $\tau=c=0$, retaining any desired independent antifields. Put
$$
                         r=T G_b b^* .
$$
This is a vector of **odd** principal spin columns. Write $\mathbb E_b$ for an independent normalized Gaussian integral with covariance $G_b$ and let $O$ be any ordered inserted polynomial in the principal, spin-auxiliary and bosonic fields and external marks. At fixed other coordinates the following identity holds with $d\eta$ the principal Berezin integral:
$$
 \begin{aligned}
 &\int d\eta\,d b_{\rm norm}\ \rho\gamma_0\, e^{H_{\rm off}}\, O(\eta,b)\\
 &\quad=\int d\eta\ \rho\,e^{H_1+\theta^T M\theta/2-r^T K r/2}\,
                       \mathbb E_b\!\left[O(\eta-r,b-G_bT^T\theta)\right].
 \end{aligned}                                                          \tag{8}
$$
Other spin columns $X_\eta$ are unchanged in this notation. This is useful on a nonperturbative measure. It eliminates every power of the equation in the new antifield dependence without any inverse of the skew kernel, by a shift of the inserted spin word and one direct kernel.

Indeed the new antifield exponent is $r^T E$. Since $S_{\rm spin}$ is quadratic in the principal spin column, including terms linear there from the other spin columns, one has exactly
$$
                    \rho(\eta)e^{r^T E(\eta)}
                         =\rho(\eta+r)e^{-r^T K r/2}.
$$
For example the cross terms in $(\eta+r)^T K(\eta+r)$ are equal since both entries are odd. Translation by $r$ has Berezinian one and preserves the top coefficient with external generators kept in the same order. The old $H_1$ is unchanged under this shift for the stated marks by the annihilation identity of section 3. The remaining Gaussian integration gives the indicated shift and exponent. In particular the sign of $-r^T K r/2$ matters as soon as two auxiliary-equation marks are kept.

For all gauge and translation marks there is a convenient unsimplified version. Let $L_b=s_g|_b+P_\tau|_b$ denote the linear operator on $b$, and define an even row $J_b=-\theta^T T+(b^*)^T L_b$. Replace the exponent on the right of (8) and the auxiliary argument by
$$
           H_1(\eta-r)+\tfrac12 J_b G_b J_b^T
                                  -\tfrac12 r^T K r,\qquad
                              b+G_b J_b^T .                            \tag{9}
$$
It follows by the same shift without discarding any mixed term. All statements allow independent $\eta$-source factors in $O$, generated before taking the top coefficient. In particular (8)–(9) describe saturated insertions. They are identities under the Berezin and auxiliary integrals. A derivative acting on their held coordinates must also differentiate $K,T,J_b$ and the shifted arguments.

For pure SYM the only extra kernel in (8) is the projection of the **direct** $CD_{\rm ad}$ between two $2h$ columns. For example at one constant spin value the spin-scalar part of a path term is killed by $h^T C h=0$. On the closed collar the off-diagonal blocks of this projected kernel decay exponentially in lattice distance uniformly in box size. To see this use $H^2\in[1/2,169]$ of Regulator. The series for $(H^2)^{-1/2}$ in $1-H^2/169$ has coefficients at most one before its factor $1/13$, norm ratio $\le1-1/338$ and hop range two per degree. The polar factor has one further hop. The tail beyond distance $l$ is bounded by $C e^{-c l}$, using graph distance with winding allowed. In SQCD the mass terms are on site or the fixed filter stencil, and the analogous bound for each direct mass block carries its actual scalar coefficient. This establishes locality of the new contact prior to any physical rescaling. It does not bound an inverse kernel or give uniform scaling of a collision of several renormalized interacting insertions.
