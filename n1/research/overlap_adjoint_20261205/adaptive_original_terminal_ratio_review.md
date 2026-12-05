# Independent review of the exact terminal comparison on adaptive rows

Issue #305. OpenAI Codex, independent transfer review. I accept the complete retained polynomial, identities (1)–(3), and the fixed-resolution normalization equivalence in `adaptive_original_terminal_ratio.md`, Git blob `9dcd72e5e1e60af8c65edee76a1def87cb38dc07`, SHA-256 `c4c5ffab52411d4d776616e6f548c9ec3a5fa590a44776ba993ebb72792735dd`.

1. Write $B=N/32$ for the physical terminal width and $b\mid B$ for the intermediate width. Composition of normalized averages gives $Q_B=RQ_b$ with $RR^*=I$; the physical scalar row factors are already included in $t_B,t_b$. If $P$ acts as $R^*R$ on the first group of adaptive rows and as zero on the others, then $F^*PF=t_bQ_B^*Q_B$. Thus $D+t_B Q_B^*Q_B=A-F^*(I-\theta P)F$ with $\theta=t_B/t_b=(b-1)/(B-1)\in(0,1]$. Removing all rows recovers $D=A-F^*F$. Sylvester's determinant identity in these two equalities gives the terminal ratio relative to the strictly positive augmented Pfaffian and the vacuum ratio relative to that same Pfaffian. The terminal coefficient alone carries the original $c_B^{r/2}$, with $r=12\cdot32^4$.

2. With $H=(I-\theta P)^{1/2}$, the terminal determinant has the symmetric representation $\det[I-H(I-S)H]$. It equals the determinant of $S+\theta P(I-S)$, including at zeros, by $\det(I-XY)=\det(I-YX)$. The symmetric matrix equals $I-H^2+HSH$ and is a contraction: it is the compression of $S\oplus I$ under the isometry $y\mapsto(Hy,(I-H^2)^{1/2}y)$. The squared determinants give nonnegative physical Majorana ratios after taking the square root of their moduli. No inversion of the residual vacuum matrix is involved.

3. To check the massless identity directly at exact kernels, put $X=A^{-1}F^*$. Then $FX=I-S$ and $DX=F^*S$. Finite matrix multiplication gives
   $$
   I-\operatorname{Re}S=X^*(\operatorname{Re}A)X
      =(I-S)^*(I-S)+S^*FF^*S.
   $$
   The first term on the right comes from $F^*F$ and the second from $\operatorname{Re}D=D^*D$. Expansion gives $\operatorname{Re}S=S^*(I+FF^*)S$. If $G=I+FF^*$, this implies $\operatorname{Re}(G^{1/2}SG^{1/2})=(G^{1/2}SG^{1/2})^*(G^{1/2}SG^{1/2})$. Consequently $2G^{1/2}SG^{1/2}-I$ is unitary in finite dimension.

4. If $Sy=0$, then $v=Xy$ obeys $Dv=0$ and $Fv=y$. Conversely if $Dv=0$, the equation $Av=F^*Fv$ gives $XFv=v$, hence $SFv=0$. These inverse maps preserve chirality on the kernel since $F$ is spin trivial. Normality of the original overlap gives $\ker D^*=\ker D$ and $A^*w=F^*Fw$ for $w$ there. For $S_s=I-F[D+s(I-D)+F^*F]^{-1}F^*$, differentiating at zero gives $S'_0=FA^{-1}(I-D)A^{-1}F^*$. It follows that
   $$
   \langle Fw,S'_0Fv\rangle
   =\langle (A^*)^{-1}F^*Fw,(I-D)A^{-1}F^*Fv\rangle
   =\langle w,v\rangle .
   $$
   In particular the compression of this derivative to the kernel is positive. The massless augmented gap gives $\|Fv\|^2\ge\|v\|^2/(28b^2)$ there, while $\|F^*F\|\le t_b+1/7$.

5. On the retained fields the numerator and denominator are exactly the adaptive expressions with the same original Haar gauge measure. For each fixed $\epsilon>0$ the discarded vacuum and compensated weights in units of $Z_0$ are exponentially small by the preceding compensated reduction. The complete fixed-resolution top density is pointwise at most a fixed constant times $G_3$, so its discarded weight obeys the same estimate with an adjusted constant. The retained vacuum integral is at least $Z_0(1-e^{-c_\epsilon V})$. Boundedness of the positive ratio at fixed terminal resolution is therefore equivalent to boundedness of the retained determinant ratio. If that ratio grows, changing from the full to the retained denominator is a multiplicative $1+O(e^{-c_\epsilon V})$ correction; the numerator tail is additive in original vacuum units. The uniform bound for the retained ratio remains a mathematical requirement.

6. In the intermediate retained polynomial the physical row coordinate is $z_{\rm phys}=c_b^{-1/2}\chi_b$. Thus the Berezin Jacobian is $d\chi_b=c_b^{-r_b/2}dz_{\rm phys}$ and cancels its scalar factor exactly. The remaining physical kernel of ratio $h=B/b$ has its original $c_h^{r/2}$ and physical mean $h^{-1/2}R\chi_b=\sqrt{c_b/h}\,R_0z$. The other entries of $z$ are exactly the auxiliary variables: their ordering relative to the complete intermediate sites does not change the sign, since the dimension of each site block is twelve. Their normalization $1/\operatorname{Pf}(C_y)$ remains necessary for an odd number of auxiliary sites. This reproduces (2) at fixed unaveraged gauge field, including the original transport history. The normalized remaining kernel integrates to one in the terminal variables, recovering the ordinary vacuum after all row integrations. At zero terminal argument it adds $\tfrac12 z^TC_z [c_bP/(hc_h)] z$. Using
   $$
   c_h=c_B(1-\theta),\qquad \frac{c_b}{hc_h}=\frac{b-1}{B-b}=\frac{\theta}{1-\theta},\qquad
   (I-\theta P)\left(S+\frac{\theta P}{1-\theta}\right)=S+\theta P(I-S)
   $$
   gives the scalar factor $c_B^{r/2}$ and precisely the numerator determinant in (1). Here $b<B$ makes $1-\theta>0$. At fixed final rank the earlier pointwise terminal-word domination extends the discarded-tail estimate to each coefficient with a common bounded gauge spectator.
