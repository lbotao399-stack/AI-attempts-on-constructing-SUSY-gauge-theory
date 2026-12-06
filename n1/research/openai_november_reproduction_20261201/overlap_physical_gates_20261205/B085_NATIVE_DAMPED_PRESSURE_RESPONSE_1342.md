# B08.5: Damped finite-order response in the original pressure measure

Fix the original positive pressure-tilted gauge law \(\nu_\mu=wP_\mu/Z_\mu\), \(p=2k\), and one \(s_i\) per Takagi pair. Write \(q_i=\mu^p/(s_i^p+\mu^p)\). On the *same* gauge history use the conditional independent Bernoulli count \(N\) with probabilities \(q_i\). For any \(0<z<1\) put
\[
 R_z(U)=\frac{P_{\mu z^{1/p}}(U)}{P_\mu(U)},\qquad
 q_i^{(z)}=\frac{zq_i}{1-q_i+zq_i}.
\]
All denominators are positive even on exact-zero sectors. With \(G_U(z)=\mathbb E[z^N\mid U]=R_z(U)^p\), differentiation shows \(z^j G_U^{(j)}(z)/j!=G_U(z)e_j(q^{(z)})\). Evaluate a finite Taylor polynomial from \(z>0\) to \(0\):
\[
 \ell_m(U,z)=R_z(U)^p\sum_{j=0}^m(-1)^j e_j(q^{(z)}),\qquad
 \ell_m(U,z)-\Pr(N=0\mid U)
  =(-1)^m\mathbb E[z^N 1_{N>m}\binom{N-1}{m}\mid U].
\]
The identity follows from \(\sum_{j=0}^m(-1)^j\binom{n}{j}=(-1)^m\binom{n-1}{m}\) for \(n>m\), and exact cancellation for \(1\le n\le m\). Thus odd \(m\) gives the physical lower bound \(Z_0/Z_\mu\ge \mathbb E_{\nu_\mu}\ell_m\); even \(m\) gives \(\Pr(N=0)\le\mathbb E\ell_m\), not directly an upper bound on \(Z_0/Z_\mu\) without taking the \(p\)-th root. At \(z=1\) this returns ordinary Bonferroni. At a positive smaller filter scale the high-occupancy remainder is geometrically damped, independently of volume:
\[
 0\le (-1)^m(\ell_m-x_U)\le
 \sum_{n=m+1}^{\infty}z^n\binom{n-1}{m}
 =\left(\frac z{1-z}\right)^{m+1},\qquad x_U=(P_0/P_\mu)^p.
\]
For \(z<1/2\) the last quantity \(\epsilon_m\) decreases geometrically with \(m\). This costs a single strictly positive auxiliary scale and only finitely many response moments of that scale, with the exact weight \(R_z^p\) inside the original integral, not products of separately annealed pressures.

For fieldwise data, take odd \(m\). The same formula gives an approximation to the **pressure ratio itself**, rather than an estimate limited by the auxiliary zero-count probability:
\[
 \mathbb E_\nu[\max(0,\ell_m)^{1/p}]
 \le Z_0/Z_\mu
 \le \mathbb E_\nu[\min(1,\ell_m+\epsilon_m)^{1/p}],
\]
where the interval width is at most \(\epsilon_m^{1/p}\) by the \(1/p\)-Hölder continuity of the root function. Root or clipping must remain inside the original same-history average. These bounds are certified if the true finite set of tilted observables or their fieldwise combinations can be controlled. No proof of a physical native-law margin.

Exact replay: 47,360 BigInt assertions on 640 synthetic five-history count ensembles at three strictly positive dampings plus the undamped reference. The damped cubic gives 993 strict certificates (counting damping settings) when the ordinary cubic is nonpositive. Every calculation retains integer gauge weights and verifies both the exact remainder and its geometric bound. This is a pressure-algebra replay, not gauge quadrature.

```js
// Exact rational checks of positively damped pressure.
function binom(n,k){if(k>n||k<0)return 0n;let b=1n;for(let j=1;j<=k;j++)b=b*BigInt(n+1-j)/BigInt(j);return b;}
function conv(a,b){const c=Array(a.length+b.length-1).fill(0n);a.forEach((v,i)=>b.forEach((w,j)=>c[i+j]+=v*w));return c}
let checks=0,improved=0;
function ck(x){if(!x)throw Error('failure at '+checks);checks++;}
for(let d=2;d<=9;d++)for(let seed=0;seed<80;seed++){
 const N=9, D=BigInt(d), A=Array(N+1).fill(0n);
 for(let h=0;h<5;h++){
  let v=[1n];for(let i=0;i<N;i++){
   let a=BigInt((seed*(i+3)+7*i*i+17*h*(i+1)+h*h)%(d+1));
   if(seed%7===0)a=h===0?0n:D;
   v=conv(v,[D-a,a]);
  }v.forEach((x,j)=>A[j]+=BigInt(h+1+seed%3)*x);
 }
 const total=A.reduce((s,t)=>s+t,0n);
 for(const [u,v] of [[1n,8n],[1n,4n],[2n,5n],[1n,1n]]){
  const B=A.map((x,j)=>x*u**BigInt(j)*v**BigInt(N-j));const trueValue=A[0]*v**BigInt(N);
  let sum=0n;
  for(let m=0;m<=N;m++){
   const fm=B.reduce((p,x,j)=>p+x*binom(j,m),0n);
   sum+=(-1n)**BigInt(m)*fm;
   const err=B.reduce((p,x,j)=>j>m?p+x*binom(j-1,m):p,0n);
   ck(sum===trueValue+(-1n)**BigInt(m)*err);
   if(v>2n*u)ck(err*(v-u)**BigInt(m+1)<=total*v**BigInt(N)*u**BigInt(m+1));
   if(m===3 && v>u){
    const standard=A.reduce((p,x,j)=>j>m?p-x*binom(j-1,m):p,A[0]);
    if(sum>0n&&standard<=0n)improved++;
   }
  }
  ck(sum===trueValue);
 }
}
console.log({checks,improved});
```
