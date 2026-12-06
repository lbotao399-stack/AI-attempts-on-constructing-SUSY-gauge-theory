# C15 native terminal-reader cost with exact captured-soft pressure

Let \(A_U=D_U+\tau P\) be the actual native terminal matrix in a common paired frame on the support of the scalar gauge tilt, and \(S_U=D_U^\dagger D_U+\tau P=\Re A_U\), where the last equality is the original overlap/GW circle identity. Positive definiteness of \(S_U\) on this support follows exactly: if its null vector has \(D_Uv=Pv=0\) then \(A_Uv=0\). Conversely no vacancy of either subspace is assumed. The same \(S_U\) is the real part of \(A_U^\dagger\) by normality. If \(v=A_U^{-1}S_U^{1/2}z\), the energy form gives
\[
 \|S_U^{1/2}v\|^2=\Re\langle S_U^{1/2}v,z\rangle,
 \qquad \sqrt{\tau}\|Pv\|\le\|S_U^{1/2}v\|\le\|z\|,
\]
and the adjoint bound holds with the same constant. Apply this at both endpoints to the exact occupancy resolvent bound of 14:12:
\[
 d_{\mathrm{occ}}(U,V)\le\frac{1+\tau}{2}
 \big\|S_U^{-1/2}(D_V-D_U)S_V^{-1/2}\big\|_1.
\]
Thus a same-fiber coupling can price the reader with the native energy denominator rather than two terminal inverse norms. This is an estimate in the actual scalar-tilted gauge law once integrated; no coupling is supplied. Differences between the two real retained frames must still be transported exactly as in 14:12.

## Captured soft channels and a sharper split

For one field let \(E=1_{\{|D|<\delta\}}\), \(E_h=I-E\), and \(G=EPE|_E\). If \(G>0\) on \(E\), which includes exact zeros captured by a charge-compatible frame, define \(T=G^{-1}EP\) as a map to \(E\). Direct identities are \(TE=I_E\), \(TP=T\), \(TT^\dagger=G^{-1}\) and \(TE_hT^\dagger=G^{-1}-I_E\). For \(x\in E\), decompose
\[
 x=P T^\dagger x-E_hT^\dagger x
   =\sqrt{\tau}P u+D^\dagger w,\qquad
 u=\tau^{-1/2}T^\dagger x,\quad
 w=-(D^\dagger)^+E_hT^\dagger x.
\]
The second leg uses only the genuine hard gap \(\delta\). The elementary energy duality identity
\[
 \|S^{-1/2}x\|^2=\min_{x=D^\dagger w+\sqrt{\tau}P u}(\|w\|^2+\|u\|^2)
\]
follows by taking the adjoint of the isometry \(y\mapsto (D S^{-1/2}y,\sqrt\tau P S^{-1/2}y)\). Hence, as an operator on the soft space,
\[
 E S^{-1}E\ \preceq\
 \tau^{-1}G^{-1}+\delta^{-2}(G^{-1}-I_E).
\]
In particular the penalty tends to \(\tau^{-1}\), not \(\tau^{-1}+\delta^{-2}\), for a perfectly captured soft space. It does not see arbitrarily small or zero singular values inside a quantitatively captured \(E\); the loss for imperfect capture is explicit. If \(E\) contains uncaptured directions one may instead apply the same dual argument on the captured spectral subspace of \(G\) inside \(E\), using \(G^+\) there; a vector \(x\) in this subspace still has \(E T^\dagger x=x\), while \(TE_hT^\dagger=G^+-\Pi_{\mathrm{ran}G}\). The uncaptured contribution to a genuine link variation is not declared small.

For the actual terminal reader there is a sharper directional energy inequality in the very same representation \(x=D^\dagger w+\sqrt\tau P u\):
\[
 \sqrt\tau\|P A^{-1}x\|
 \le \tfrac12\big(\|u\|+\sqrt{\|w\|^2+\|u\|^2}\big).
\]
Indeed with \(a=\|D A^{-1}x\|\), \(b=\|\sqrt\tau P A^{-1}x\|\), energy gives \(a^2+b^2\le a\|w\|+b\|u\|\); complete the two squares. The same lemma applies to the adjoint reader with \(D\) and \(D^\dagger\) interchanged. For native hard input \(x\in E_h\) use \(u=0\) and \(\|w\|\le\delta^{-1}\|x\|\), recovering the exact factor \(1/2\) in this end. For a soft recipient \(x\in E\), use the above \(G^{-1}\) quadratic forms for \(\|u\|^2,\|w\|^2\) under the lens. Applying the two endpoints to any signed nuclear/rank-one expansion of an actual link difference prices each hard, captured-soft, and uncaptured-soft variation separately; no frame-rank factor enters. This is compatible with occupancy-conditioned same-scalar-tilt transport, whose native cost is still open. No physical abundance of captured frames or closure is claimed.

## Exact reproducible checks

The first loop checks the sharper soft metric on rational rank-one mixing across a genuinely singular soft coordinate (plus regular small-energy variants). The second tests the completed-square lens implication, with rational nonnegative exact values. Finite tests check the algebra, not occurrence or transport in the physical gauge law.

```js
let gram=0,lenses=0,boundary=0;
for(let t=1n;t<=29n;t++)for(let r=0n;r<=35n;r++)
for(let h=1n;h<=23n;h++)for(let s=0n;s<=4n;s++){
 // c²=1/(1+r²), 1−c²=r²/(1+r²), tau=t, delta²=h, soft H=s
 const d=1n+r*r, A=s*d+t, B=t*r, C=h*d+t*r*r;
 // (S^-1)00=C*d/(A*C−B²).
 // sharper rhs=d/t+r²/h; compare by positive cross multiplication.
 const det=A*C-B*B;
 if(det<=0n || C*d*t*h>det*(d*h+r*r*t))throw Error('Gram');
 if(s===0n&&C*d*t*h!==det*(d*h+r*r*t))throw Error('sharp singular');
 gram++;
}
for(let a=0n;a<=24n;a++)for(let b=0n;b<=24n;b++)
for(let u=0n;u<=23n;u++)for(let w=0n;w<=23n;w++){
 if(a*a+b*b>a*w+b*u)continue;
 if(2n*b>u&&(2n*b-u)**2n>u*u+w*w)throw Error('lens');
 lenses++;
 if(w===0n&&a===0n&&b===u){boundary++; if((2n*b-u)**2n!==u*u+w*w)throw Error('sharp lens');}
}
console.log({gram,lenses,boundary});
```
