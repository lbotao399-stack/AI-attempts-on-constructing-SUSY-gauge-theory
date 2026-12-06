// Exact matrix, Haar, truncation and native sheet geometry replay.
// This checks the certificate ingredients, not a physical coefficient's sign.
const L=(n)=>[...Array(n).keys()];
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{if(b<0n){a=-a;b=-b;} const g=gcd(a,b);return [a/g,b/g];};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d), times=([a,b],[c,d])=>Q(a*c,b*d);
const neg=([a,b])=>[-a,b], sub=(a,b)=>plus(a,neg(b)), recip=([a,b])=>Q(b,a);
const le=([a,b],[c,d])=>a*d<=c*b;
const abs=([a,b])=>Q(a<0n?-a:a,b);
const pow=(a,n)=>n?times(a,pow(a,n-1)):Q(1n);
const qInt=(a)=>Q(BigInt(a));
const C=(n,r)=>{let a=1n;for(let i=1;i<=r;i++)a=a*BigInt(n-r+i)/BigInt(i);return a;};
let checks=0;
const ck=(v)=>{if(!v)throw Error("B02 certificate fixture");checks++;};
// Known square lambda = (a/b)^2 densely sampled in the true [1,49] interval.
for(const b of L(5).map(x=>x+1))for(let a=b;a<=7*b;a++)for(const k of [2,8,18,36]){
 const r=Q(BigInt(b),BigInt(a)), lam=recip(times(r,r)), one=qInt(1), two=qInt(2);
 const x=sub(one,times(lam,Q(1n,49n)));
 let q=Q(0n),xj=one;
 for(let j=0;j<=k;j++){
    q=plus(q,times(Q(C(2*j,j),4n**BigInt(j)),xj));xj=times(xj,x);
 }
 q=times(q,Q(1n,7n));
 ck(le(Q(1n,7n),q)&&le(q,r));
 ck(le(sub(r,q),times(qInt(7),pow(Q(48n,49n),k+1))));
 const H=12, y=times(sub(one,q),Q(1n,2n));
 let inv=Q(0n),yj=one;
 for(let j=0;j<=H;j++){inv=plus(inv,yj);yj=times(yj,y);}
 inv=times(inv,Q(1n,2n));
 ck(le(abs(sub(inv,recip(plus(one,q)))),pow(Q(3n,7n),H+1)));
 const g1=t=>times(times(t,t),recip(plus(one,t)));
 const g2=t=>times(times(times(t,t),plus(one,times(two,t))),recip(times(two,times(plus(one,t),plus(one,t)))));
 const g1q=times(times(q,q),inv),g2q=times(Q(1n,2n),times(times(q,q),times(plus(one,times(two,q)),times(inv,inv))));
 const err=times(qInt(100),plus(pow(Q(48n,49n),k+1),pow(Q(3n,7n),H+1)));
 ck(le(abs(sub(g1q,g1(r))),err));ck(le(abs(sub(g2q,g2(r))),err));
}
for(const p of [101,1009,1013]){
 const m=x=>(x%p+p)%p, powm=(x,k)=>k===0?1:(k%2?m(x*powm(x,k-1)):powm(m(x*x),k/2));
 const inv=x=>{if(!m(x))throw Error("singular fixture");return powm(m(x),p-2);};
 const mm=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,i)=>m(s+x*B[i][j]),0)));
 const tr=A=>A[0].map((_,j)=>A.map(row=>row[j]));
 const eye=n=>L(n).map(i=>L(n).map(j=>+(i===j)));
 const eq=(A,B)=>A.forEach((row,i)=>row.forEach((x,j)=>ck(m(x-B[i][j])===0)));
 const add=(A,B,s=1)=>A.map((row,i)=>row.map((x,j)=>m(x+s*B[i][j])));
 const matInv=A=>{
   const V=A.map((row,i)=>row.concat(eye(A.length)[i])), n=A.length;
   for(let i=0;i<n;i++){
      const j=V.findIndex((r,j)=>j>=i&&m(r[i]));
      if(j<0)throw Error("root Gram");
      [V[i],V[j]]=[V[j],V[i]];
      const z=inv(V[i][i]); V[i]=V[i].map(v=>m(v*z));
      for(let j=0;j<n;j++)if(j!==i){
          const z=V[j][i];V[j]=V[j].map((v,k)=>m(v-z*V[i][k]));
      }
   } return V.map(row=>row.slice(n));
 };
 const E=L(8).flatMap(x=>L(3).map(j=>[x,x^(1<<j)]));
 const D=E.map(([x,y])=>L(7).map(j=>+(x===j+1)- +(y===j+1)));
 const W=E.map((_,i)=>E.map((_,j)=>+(i===j)));
 const DtW=mm(tr(D),W), G=mm(DtW,D), V=matInv(G);
 eq(mm(V,G),eye(7));
 const P=add(eye(24),mm(mm(D,V),DtW),-1);
 eq(mm(P,P),P);eq(mm(DtW,P),L(7).map(()=>L(24).map(()=>0)));eq(mm(tr(P),W),mm(W,P));
 for(let s=0;s<20;s++){
  const B=E.map(([x,y],i)=>L(3).map(j=>m((j+2)*(x*x+s+1)+(i+y)*(s+3))));
  const mean=mm(mm(V,DtW),B).map(row=>row.map(x=>m(-x)));
  eq(add(mm(D,mean),B),mm(P,B));
 }
 const h=a=>{
   if(a.some(x=>x%2))return 0;
   let ans=1, d=a.reduce((x,y)=>x+y/2,0);
   for(const x of a)for(let j=0;j<x/2;j++)ans=m(ans*(2*j+1)*inv(2));
   for(let j=0;j<d;j++)ans=m(ans*inv(j+2));
   return ans;
 };
 for(let x=0;x<=7;x++)for(let y=0;y<=7;y++)for(let z=0;z<=7;z++)for(let w=0;w<=7;w++){
   const a=[x,y,z,w], H=h(a);
   ck(m(L(4).reduce((u,j)=>u+h(a.map((x,i)=>x+2*+(i===j))),0))===H);
   ck(H===h([w,y,x,z]));
 }
 for(const i of L(4)){let a=L(4).map(j=>2*+(j===i));ck(m(4*h(a))===1);}
}
for(let T=4;T<=400;T+=2)for(let L0=6;L0<25;L0++){
 const d=(x,y)=>Math.min(Math.abs(x-y),T-Math.abs(x-y));
 const cut=[0,1,T/2,(1-T/2+T)%T];
 const active=L(T).filter(t=>cut.some(c=>d(t,c)<=L0));
 ck(active.length<=Math.min(T,4*(2*L0+1)));
 for(const c of cut)for(const j of [-4,4])ck(active.includes((c+j+T)%T));
}
console.log(checks+" exact rooted geometry, Gaussian, quaternion Haar and rational interval comparisons");
