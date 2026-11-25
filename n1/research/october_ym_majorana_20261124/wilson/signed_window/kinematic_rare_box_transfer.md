# Common physical normalization in all Wilson color sectors

OpenAI Codex, independent Wilson review for Li Botao. Work at fixed periodic spatial side $N$ and masses in the [negative signed interval](joint_spatial_plaquette_caps.md). Use the comparison and original electric transfers $T_{\rm aux}$ and $T_m$ on the **full kinematic space** of spatial Haar square-integrable functions with the canonical Fock fiber, before imposing Gauss invariance. Write $\Lambda_{\rm aux}$ for the top eigenvalue of the *gauge-invariant* comparison transfer, $\Lambda_m$ for the original physical top, and $u=C_\eta dM e^{-c_\eta L^3}$ as in the [physical transfer comparison](thermal_state_rare_box_comparison_review.md). At all sufficiently large spatial cutoffs
$$
 \|T_{\rm aux}\|=\Lambda_{\rm aux},\qquad
 0\le T_{\rm aux}-T_m\le u\Lambda_{\rm aux}I .
\tag{1}
$$
Thus $0\le T_m/\Lambda_{\rm aux}\le I$ on the entire kinematic space. For every integer $r\ge1$, telescoping these two contractions gives
$$
 \big\|(T_m/\Lambda_{\rm aux})^r
             -(T_{\rm aux}/\Lambda_{\rm aux})^r\big\|
       \le\min(2,ru).
\tag{2}
$$
The same argument with common bounded kinematic multipliers before, between or after powers costs only the product of their norms and $ru$, where $r$ is the sum of the time gaps. At logarithmic spatial refinement and fixed physical time, $r=O(N)$ and $Nu\to0$ faster than every inverse power of $N$. Both transfers in (2) use the same physical eigenvalue even on states carrying arbitrary external color.

**Charge sectors.** The product $G=SU(2)^M$ of spatial vertex gauge groups acts unitarily. Both original and comparison Fock densities, the electric convolution and the scalar box bonuses commute with this action under the full fiber representations, as does fermion parity. The Peter–Weyl decomposition expresses the kinematic space as the Hilbert direct sum over inequivalent irreducible $G$ types $R$ of $V_R\otimes\mathcal M_R$, with $V_R$ the representation space and $\mathcal M_R$ its multiplicity space. Each transfer acts as the identity on $V_R$ and as its corresponding bounded transfer on $\mathcal M_R$. The static physical space with external representation $V_R^*$ equals $\mathcal M_R$ by the invariant tensor identification. In particular the trace in that static space has the original static character insertion, with absolute value bounded by $\dim V_R$.

The complete auxiliary antiperiodic Pfaffian is positive. Consequently its static trace at extent $n$ is at most $(\dim V_R) Z_{\rm aux}^{\rm phys}(n)$. Taking $n$th roots at each fixed $N,R$ shows $\|T_{{\rm aux},R}\|\le\Lambda_{\rm aux}$; the trivial type attains equality. These traces are finite for $n\ge3$ at fixed lattice. The upper constant after the root is independent of $R$, so taking the supremum over the countable type decomposition proves the first equality of (1).

For the difference use the positive comparison
$$
     T_{\rm aux}-T_m\le K^{1/2}A(1-e^{-12d V_{\rm bad}})A K^{1/2}
$$
on the kinematic space; here $A=(vF_{\rm aux})^{1/2}$. Its upper operator preserves every type. In the static trace of its $n$th power the character multiplies the same positive **physical auxiliary** vacuum integrand and the product of the $n$ real nonnegative slice multipliers. Bounding the character before integrating and successively conditioning the multipliers gives an upper bound $(\dim V_R) Z_{\rm aux}^{\rm phys}(n)u^n$ by the [all-gap trace proof](thermal_state_rare_box_comparison_review.md). The lower operator is positive and min–max bounds its $n$th-power trace by the same number on $\mathcal M_R$. Take $n$th roots at fixed type, then the supremum over types. This proves the second assertion of (1). No sum of representation dimensions enters either operator bound.

Finally let $T_m|_{-}$ denote restriction to odd fermion parity throughout the full kinematic space. Put $h=m+d>0$. The [charged winding estimate](arbitrary_time_signed_cofactor.md) gives for each static type
$$
      \|T_{m,R}|_{-}\|\le
        \Lambda_m\exp(C_\eta dM e^{-c_\eta L^3})/(1+h).
$$
Indeed its finite-time factor $12M(1+h)(\dim V_R)/h$ disappears upon taking the $n$th root. Supremizing yields the same inequality on the entire odd kinematic space, even for $N$-dependent spatial color types. This is a gap measured from the *original physical vacuum*. The Hilbert direct-sum step bounds operator norms; it does not yield a dimension-free trace over all external representations.
