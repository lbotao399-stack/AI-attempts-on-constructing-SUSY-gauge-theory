# X3/C14: hybrid weighted boundary estimate at the actual local overlap gap

Use the original AP overlap \(D\) on one actual gauge field, its uniformly exponentially localized kernel, and \(H=D^\dagger D\). Let \(\Omega\) be any coercive cell for this field, with all-output singular lower bound \(\nu>0\) on vectors supported in \(\Omega\); \(P=1_\Omega\), \(Q=1-P\). Set \(\phi(x)=d(x,\Omega^c)\) and \(W=e^{\alpha\phi}\), \(\alpha=c\min(\nu,1)\), with a small cutoff-independent \(c\). For \(f=Dv\), the weighted Dirichlet equation is
\[
 B W Pv=P W D^\dagger W^{-1} Wf-WPHQv,\qquad B=WPHPW^{-1}|_{\Omega}.
\]
Apply the 12:42 real-part conjugation estimate, obtained by the exact symmetric kernel factor \(\cosh(\alpha(\phi_x-\phi_y))-1\), which is \(O(\alpha^2)\) in operator norm by exponential row/column sums. Thus \(\Re\langle u,Bu\rangle\ge\frac12\|Du\|^2\) and \(\|B^{-1}\|\le 2/\nu^2\). For the first-order operator, if \(Bu=P W D^\dagger W^{-1}g\), the RHS paired with \(u\) is controlled by \((\|Du\|+C\alpha\|u\|)\|g\|\), because \(W^{-1}DW-D\) is \(O(\alpha)\) by the same weighted Schur argument. Consequently
\[
 \|B^{-1}P W D^\dagger W^{-1}\|\le C/\nu.
\]

Write \(d_\mathrm{ext}(y)=d(y,\Omega)\) for exterior points. Fix \(L=C_0\log_+(1/\nu)+C_1\), with constants chosen below, and split \(Qv=v_{\le L}+v_{>L}\) by \(d_\mathrm{ext}\). On the near part do NOT estimate \(H\) directly: \(WPHv_{\le L}=P W D^\dagger W^{-1}W Dv_{\le L}\). Since \(W v_{\le L}=v_{\le L}\) and \(\|W D W^{-1}\|\le C\), the weighted inverse costs \(C/\nu\), independent of the collar width. On the far part use the weighted exponential \(H\) kernel directly: for \(x\in\Omega,y\notin\Omega\), both \(\phi(x)\) and \(d_\mathrm{ext}(y)\) are \(\le d(x,y)\), and the kernel is bounded by \(Ce^{-a d(x,y)}\). In particular weighted Schur gives
\[
 \|WPHv_{>L}\|\le C e^{-a_1 L}\,
      \|e^{-a_1(d_\mathrm{ext}-L)}v_{>L}\|
\]
for some fixed \(a_1>0\) (the sum of the exponents assigned to \(\phi,d_\mathrm{ext}\) is at most \(\alpha+a_1<a\)). Taking \(C_0\ge1/a_1\) compensates the one extra \(1/\nu\) from the zero-order inverse. Combining both pieces and unweighting the core gives the sharpened native bound
\[
 \|1_{\phi\ge r}v\|
 \le\frac{C}{\nu}\left[
  \|e^{-\alpha(r-\phi)}f\|+
  e^{-\alpha r}
  \|e^{-a_1(d_\mathrm{ext}-L)_+}Qv\|
 \right].
\]
Use its minimum with the unexpanded exterior collar estimate \(C\nu^{-2}e^{-\alpha r}\|e^{-a_1 d_\mathrm{ext}}Qv\|\) when appropriate, applying the common source term only once. The boundary improvement uses the actual local gap and the original first-order source; no cancellation of contacts is assumed. For a physically contacted reader keep \(f=(j-mv-\tau P_{\rm term}v)/(1-m)\) intact if using \(D\), or redo the proof for \(D_m\) and use \(f_m=j-\tau P_{\rm term}v\). No locality of \(P_{\rm term}\) enters this replacement. For the original smooth D-m family the gap substitution \(\nu_m^2=m^2+(1-m^2)\nu^2\) holds by GW. If conditioning on \(\nu\ge g\), fix \(L\) and \(\alpha\) via \(g\) and replace the prefactor by \(C/g\). No arbitrary-gauge gap or native expectation is proved.

Exact algebra fixture: using signed AP cycle shift \(T\), use \(2D=I-T\) in the fixture (flat one-dimensional overlap), so \(4H=(I-T^*)(I-T)\). The split of exterior forcing into near first-order and far second-order pieces and zero far forcing at range one were verified in 415,072 exact integer assertions. This is an algebra confirmation, not a physical gauge average.

~~~js
let checks=0;
const eq=(a,b)=>{if(a!==b)throw Error([a,b]);checks++};
for(let n=8;n<=48;n+=2)for(let m=2;m<n-2;m+=2)for(let lo=0;lo<n;lo+=3){
 const shape=Array.from({length:n},(_,x)=>(x-lo+n)%n<m);
 const T=v=>v.map((_,x)=>x+1===n?-v[0]:v[x+1]);
 const TT=v=>v.map((_,x)=>x===0?-v[n-1]:v[x-1]);
 const D=v=>T(v).map((y,x)=>v[x]-y);
 const A=v=>TT(v).map((y,x)=>v[x]-y);
 const H=v=>D(A(v));
 const out=Array.from({length:n},(_,x)=>shape[x]?0:(33*x+7*m+11*lo)%97-48);
 const dep=x=>Math.min(...shape.map((v,i)=>v?Math.min((x-i+n)%n,(i-x+n)%n):n));
 for(let l=1;l<=4;l++){
 const near=out.map((v,x)=>dep(x)<=l?v:0),far=out.map((v,x)=>dep(x)>l?v:0);
 const p=H(out),q=A(D(near)),r=H(far);
 for(let x=0;x<n;x++)if(shape[x]){
 eq(p[x],q[x]+r[x]);eq(r[x],0);
 }}
}
console.log(checks);
~~~
