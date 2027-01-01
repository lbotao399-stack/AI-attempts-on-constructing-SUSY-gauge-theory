# When a chiral-square deformation admits an exact filtered charge

We now allow a nonperturbative lowering variable $t$. The question is whether the **three simultaneous identities** for a differential, a chiral action and a square homotopy can be solved with prescribed diagonal operators. The answer below is necessary and sufficient in the category of filtered **linear** operators. It includes the original contractible pairs. The freedom on free modules is important for interpreting the result physically.

The input may be [the formal fan model](all-jets.md) specialized at fixed nonzero loop parameter. The necessity of the secondary contraction is related to [Quantum-BPS-Ring Theorem 9.2](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md). We give the reverse construction as well.

## 1. Criterion and explicit charge

Use a bigraded complex with $N\ge0$ and ghost number $r$ modulo parity for signs. Let $d,L,H$ have changes $(0,1),(2,2),(4,3)$ in $(N,r)$. Suppose
\[
 d^2=[d,L]=0,\qquad \{d,H\}=L^2,\qquad [L,H]=H^2=0 .                \tag{1}
\]
Take a homogeneous splitting of $E=H(d)$ with inclusion $i$, projection $p$ and contraction $s$, so $pi=1$, $ds+sd=1-ip$, $s^2=si=ps=0$. Write
\[
 S=pLi,\quad T=pHi-pLsLi,\quad K=\ker S/\operatorname{im}S .
\]
We have $S^2=0$ and $ST=TS$. Write $\tau$ for the induced odd operator on $K$.

**Theorem.** Fix $\xi\ne0$ and give $t$ bidegree $(4,4)$. There exist homogeneous filtered linear maps with the specified constant terms
\[
 Q=d+O(t),\quad \mathcal L=L+O(t),\quad \mathcal H=H+O(t)
\]
satisfying
\[
 Q^2=0,\qquad [Q,\mathcal L]=0,\qquad
          \{Q,\mathcal H\}=\mathcal L^2-t\xi\,1                     \tag{2}
\]
if and only if the complex $(K,\tau)$ is acyclic. In fact $\tau^2=0$. If the criterion holds, split $E=F\oplus K$ over $\mathbb C[S]/S^2$, with $F$ free, and choose $r_\tau$ on $K$ of bidegree $(-4,-3)$ satisfying
\[
              r_\tau^2=0,\qquad \tau r_\tau+r_\tau\tau=1 .
\]
Extend it by zero on $F$. One solution has
\[
                         Q=d-t\xi\,i r_\tau p .                       \tag{3}
\]
We do not impose $[\mathcal L,\mathcal H]=\mathcal H^2=0$ on the deformed data. No deformation of other products is asserted. The maps constructed below are polynomial in $t$. They use projections that need not have finite differential order on the original jets.

## 2. The secondary complex

The relation $S^2=0$ follows from (1). For the commutation with $T$, set $P=ip=1-ds-sd$. Expanding gives
\[
 ST-TS=p\big(LPH-HPL-LPLsL+LsLPL\big)i .
\]
The first two terms reduce to $-pLsL^2 i+pL^2sLi$ because $[L,H]=0$ and $\{d,H\}=L^2$. The last two give their negatives, since $dL=Ld$. Thus $T$ descends to $K$.

On a closed lift $x$ of a class killed by $S$, choose $dw=Lx$. The secondary class is represented by $Hx-Lw$. It is closed and independent modulo $\operatorname{im}S$ of the choice of $w$ or the closed lift. Indeed replacing $x$ by $x+du$ and $w$ by $w+Lu$ changes it by $-dHu$. With $x=i[x]$ and $w=sLx$ this gives $T$ on the quotient. Moreover
\[
     L(Hx-Lw)=Hdw-L^2w=-dHw .
\]
Using $-Hw$ for the new primitive gives $H(Hx-Lw)+LHw=0$. This proves $\tau^2=0$ and makes its splitting independence clear.

## 3. Two operations on simultaneous solutions

All brackets in this section are graded. If $[Q,A]=0$ with $A$ even and $B$ odd, set $R=[Q,B]$. Then replacing
\[
             A\longmapsto A+R,\qquad
             C\longmapsto C+AB+BA+BR                               \tag{4}
\]
preserves $[Q,C]=A^2-t\xi$. Indeed the change on the left is $AR+RA+R^2$. This operation is invertible by applying it with $-B$ to the new pair. One may also add a $[Q,-]$ boundary to $C$.

For a $[d,-]$-closed homogeneous operator $Z$, an explicit identity is
\[
       Z-P Z P=[d,\ s Z+(-1)^{|Z|}P Z s].
\]
It follows by expansion. For $Z=L$ write $B_0=sL+PLs$, so $[d,B_0]=L-iSp$ and $pB_0i=0$. Undoing (4) with $B_0$ at order zero replaces $L$ by $iSp$ and replaces the projection $pHi$ by $T$. Indeed
\[
        p B_0 [d,B_0]i=pLsLi,\qquad
        p\big((iSp)B_0+B_0(iSp)\big)i=0 .
\]

We also use a fact on $E$ alone. Any homogeneous $W$ commuting with $S$ and inducing zero on $K$ is $SA+AS$. Choose pairs $u,Su$ spanning $F$ and a homogeneous complement representing $K$. Let $J(Su)=u$ and $J=0$ on $u,K$, and write $P_K$ for projection to that complement. Then $SJ+JS=1-P_K$ and one can take
\[
                        A=JW+P_K WJ .
\]
The sum is $W-P_K W P_K=W$. All splittings can be made equivariant for compact rotations when the input maps are equivariant.

## 4. Necessity

The first coefficient of $Q$ anticommutes with $d$. By the identity of §3 it can be put in the form $i e p$ by a conjugation equal to the identity at $t=0$. Explicitly if the coefficient differs from $i e p$ by $[d,B]$, conjugate by $1+tB$ on the left and its inverse on the right. The next coefficient in $Q^2=0$ implies $e^2=0$ after projection. Apply the inverse of (4) with $B_0$ to the full data. At order zero the chiral action is now $iSp$ and the homotopy projects to $T$. At first order, projecting both equations gives
\[
               [e,S]=0,\qquad \{e,T\}=SM+MS-\xi\,1_E,              \tag{5}
\]
where $M$ is the projected first correction of the transformed action. Passing to $K$ gives $\{\bar e,\tau\}=-\xi$. Thus both $\bar e$ and $\tau$ are contractible. This part uses no bound on the differential order of the lowering maps.

## 5. Sufficiency with the original diagonal data

Acyclicity gives $r_\tau$ by choosing preimages of boundaries, zero on the chosen preimages themselves. Define $Q$ by (3). Let $J$ reverse the free pairs as in §3 and $\widetilde\tau=P_K T P_K$. Start with
\[
         \mathcal L'=i(S+t\xi J)p,\qquad
         \mathcal H'=i\widetilde\tau p-t\xi s .
\]
On $F$, $(S+t\xi J)^2=t\xi$. On $K$ the square is zero and the contraction contributes $-t\xi$. On the original contractible pairs the term $-t\xi s$ supplies the same negative scalar. The commutator of $Q$ with $\mathcal L'$ is zero, so these maps solve (2).

The difference $T-\widetilde\tau$ commutes with $S$ and induces zero on $K$. Choose $A$ as in §3 for this difference and apply (4) with $B=iAp$. This leaves the diagonal chiral action unchanged and changes the projected homotopy to $T$ at order zero. Next apply (4) with $B=B_0$. By §3 the action at $t=0$ is now $L$ and the projected homotopy is $pHi$. The difference between $H$ and the current constant term is $[d,-]$-closed with zero projection, hence $[d,G]$ by §3. Add $[Q,G]$ to the homotopy. This restores exactly the prescribed $H$. Here $B_0,iAp$ have bidegree $(2,1)$ and $G$ has $(4,2)$, so every step respects the grading. This proves sufficiency.

There is explicit freedom in (3). On $F$ one can add $t i e_F p$ for any square-zero $e_F$ of the first lowering bidegree commuting with both $S,J$ and supported on $F$. This changes none of the starting equations or the restoration argument. For example on free pairs $U,SU$ and $C,SC$ at $(14,5),(16,7)$ and $(10,2),(12,4)$ it permits $U\mapsto c C,\ SU\mapsto c SC$ with arbitrary $c$. That example presupposes both free pairs. The simultaneous identities by themselves do not measure the product of $X$ with its partner.

## 6. Consequences for the jet charge

On the first isolated pair the table and the normalization in [secondary.md](secondary.md) give $\tau[X]=h[P]$. Both classes are killed by $S$ and neither is in its image, by the neighbouring grades. Thus $r_\tau[P]=[X]/h$ on this summand, and (3) gives the coefficient $-\xi/h$ in the units there. The explicit map $X\lambda$ in [quantum-q.md](quantum-q.md) realizes this choice of inclusion and projection. A statement about the whole jet algebra would additionally require the criterion on **every** other summand and any further physical chain identities.

More generally, if $a_N$ denotes the dimension of $K$ at fixed remaining conserved gradings along a $\tau$-chain starting at its lowest grade $N_0$, the ranks are forced successively by $r_{N_0-4}=0$ and $r_N=a_N-r_{N-4}$, where $r_N$ is the rank out of $N$ and the chain advances by $(4,3)$. Negative ranks or a rank exceeding the next dimension exclude (2) with nonzero $\xi$ for those diagonal data. The same ranks occur for $\bar e$ in reverse since its complex is also exact and is bounded at the same end. This gives tests on the perturbative data even before any lowering integral is evaluated.

The hypothesis (1) is stronger than an arbitrary physical square homotopy. The all-jet note realizes it in a formal model. The converse construction gives linear operators, with choices of complements, even when no compatible spatial product has been found. It does not establish that the microscopic theory implements a chosen deformation, that $\xi$ is nonzero, or that the physical and formal square homotopies agree.

The [twenty-state check](test_deformation.py) includes a truncated chiral module with nonzero $L^2$, a separate pair giving $T[X]=h[P]$ entirely through $-pLsLi$, free chiral pairs with two different possible ranks, and a closed change on contractible pairs that needs the final $G$ correction. It verifies the three polynomial identities, the grading and recovery of the diagonal data over the rationals. This is a test of the construction and its freedom, with no microscopic data as inputs.
