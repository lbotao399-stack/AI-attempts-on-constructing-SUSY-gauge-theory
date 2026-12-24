# Centering in the presence of arbitrary coarse faces

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [reserve (1)–(8)](overlap_full_activities_reserve_dec24.md)
through **798a7cdf57bd61d9090afbf59bbb0cadfb0a99ae**.
The symbols in (5)–(8) there refer to the full list, before
any deletions.

## 1. A partition, including the center plaquette $-1$

At the outgoing threshold $R\ge1$ use the smooth $q_P$
of [domain §2](overlap_full_activities_domain_dec24.md).
Insert one at each coarse face as $q_P+(1-q_P)$. Let $H$
be the faces selecting $1-q_P$. On the support, including
the support of any fixed derivatives, put
$$
 \begin{aligned}
  F_P&=\sqrt\beta\,\operatorname{Im}V_P,\qquad
  f_P=\mathbf 1_{P\notin H}F_P,\qquad \|f\|_\infty\le2R,\\
  &\sqrt\beta |1-V_P|\ge R\quad(P\in H),\qquad
    \sqrt\beta |1-V_P|\le 2R\quad(P\notin H),\\
  y&=-T_J^2 L f,\qquad u=T_J\phi,\qquad
                      v=(y+u)/\sqrt\beta .
 \end{aligned}                                                       \tag{1}
$$
Here $\phi$ has three real coordinates per hard link. This is
a change of variables at fixed $V,H$. The indicators in the
formula for $f$ specify a subset in a finite sum. They are
independent of the differentiable coarse variables.
All support estimates involving an unflagged face can use a
smooth auxiliary extension, identically one on the chord
interval through $2R/\sqrt\beta$ and zero from $3R/\sqrt\beta$
on, multiplying a factor that needs this restriction.
In a term of the sum this changes nothing because of its
$q_P$. Use $3R$ in the bounds for such extended factors.
The same extensions may be made after grouping at fixed
support. If a factor depends on whether a nearby face is
flagged, include that face in its support.

Use **half** the coarse reserve from (3) of reserve as
the new permanent term, $d_{\rm out}=d'/2$. Add to (8) there
one further positive term $d'|\operatorname{Im}V_P|^2/2$
per face. A selected omission of this latter term is denoted
by $d_P=1$, with $d_P=0$ otherwise. Always select it on $H$.
The factor still to integrate, after extracting the displayed
reference, is exactly
$$
 \exp\!\left\{-\frac{d'}2
        \left(\beta|1-V_P|^2-(1-d_P)|F_P|^2\right)\right\}.          \tag{2}
$$
For $d_P=0$ the difference in parentheses is
$\beta|1-V_P|^4/4$. For $d_P=1$ it controls the whole
squared chord, even at $V_P=-1$.

## 2. The exact residual factors

At a hard link $e$ let $d_e$ select omission of the
corresponding first term in (8) of reserve. For a piece
$\gamma$ let $d_\gamma$ do the same for the second type.
The choices below omit all terms seeing a masked argument
in (1). Thus the undeleted terms can use $f$ or $F$
interchangeably. The permanent term is never deleted.
Use
$$
 \begin{aligned}
 a_\gamma&=Q_\gamma(y,f),&
 \ell_\gamma u&=\left.\frac{d}{dt}Q_\gamma(y+tu,f)\right|_{t=0},&
 P_\gamma(u)&=Q_\gamma(u,0),\\
 l&=K^0 y+L f=-K_J L f,&
 {\cal R}_\gamma&=\beta R_\gamma((y+u)/\sqrt\beta,V).
 \end{aligned}                                                       \tag{3}
$$
Here $\ell_\gamma$ and $l$ are linear forms using the
real product metric, and $P_\gamma$ is a quadratic form,
not a face. Use $\mathcal R_\gamma=0$ on the incoming
deletion list $D$ without changing the other quantities.
From (5)–(7) of reserve,
$$
  \sum_{\gamma\ \mathrm{pieces}}\ell_\gamma=l-2d'y,\qquad
  \sum_{\gamma\ \mathrm{pieces}}P_\gamma(u)+d'\|u\|^2
                 =\tfrac12\|\phi\|^2+\tfrac12\langle\phi,K_J\phi\rangle .
$$
The product remaining after extracting the reference and
the standard Gaussian consists of (2) and
$$
 \begin{aligned}
 &\prod_e \exp(-d_e d'|y_e|^2),\\
 &\prod_\gamma
   \exp\!\left[-\mathcal R_\gamma+(1-d_\gamma)a_\gamma+
                                  \ell_\gamma u+P_\gamma(u)\right],\\
 &\exp(-l u)\,
               \exp(-\langle\phi,K_J\phi\rangle/2).
 \end{aligned}                                                       \tag{4}
$$
The last line is factored by hard link and ordered pair
of hard links, respectively. Multiplying out cancels the
linear terms and all artificial quadratic terms. In particular
an incoming deletion removes no Hessian in the definition
of $T_J$. This is important for the bounds uniform in the
incoming list.

Keep the hard Haar factors $J(v_e)/J(0)$ from reserve (1)
and the original or inherited $q$ factors other than the
incoming omissions. The hard-link change contributes
$$
  \left[(2\pi/\beta)^{3/2}J(0)\right]^{240 V_3}
                          \det T_J .                                \tag{5}
$$
The integration now uses independent normalized standard
Gaussians, all orbit Haar variables and the original outgoing
gauge measure. Here $V_3$ is the number of outgoing sites.
The gauge density has introduced no field-independent
normalization other than (5) and the already specified
incoming constants.

## 3. Where omissions are used

Use graph distance on the outgoing lattice from a link or
piece to $H$, using the starting cell or a fixed cell of
its support. Let $L_0\ge1$ bound the distances from such
anchors to every site in the supports in (1)–(4), including
all input dependencies of their **coefficients**, and the
distance across a support. It can be taken to be
$20(J+2)(1+l_0)$ after enlarging the incoming range $l_0$
to cover the grouping in reserve §§1–2. A fixed further
enlargement causes no change. Take an integer $L_1\ge L_0$
to be fixed by the estimate below. On anchors at distance
$t$ define
$$
       h(t)=\min(1,\max(0,1-(t-2L_0)/L_1)).
$$
Write $h_\gamma,h_e$ for the values at piece and link
anchors. At infinite distance put $h=0$. Take
$d_e=d_\gamma=1$ out to $3L_0+L_1$, and $d_P=1$ out
to $6L_0+L_1$, using zero beyond. The letter $h$ here
denotes this numerical weight only. It is unrelated to a
source radius. Only zero or one is ever used for the
**actual** omissions. Each omitted term can be charged to
one face of $H$, with at most the number of terms in
the specified ball charged there. Supports include these
balls when testing for flags. There are no outgoing omissions
without a flag. In particular no omission is needed just
because a hard integration variable is large.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
