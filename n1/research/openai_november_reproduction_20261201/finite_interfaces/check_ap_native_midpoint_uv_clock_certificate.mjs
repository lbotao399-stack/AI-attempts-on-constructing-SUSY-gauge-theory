import assert from 'node:assert/strict';
let tests=0;
const A=(a,b)=>[a[0]*b[1]+a[1]*b[0],a[1]*b[1]],V=(a,b)=>[a[0]*b[0],a[1]*b[1]],S=(a,b)=>A(a,[-b[0],b[1]]),T=(a,b)=>a[0]*b[1]<=b[0]*a[1],P=(a,k)=>[a[0]**BigInt(k),a[1]**BigInt(k)],Q=(a,b=1)=>[BigInt(a),BigInt(b)], Z=Q(0),I=Q(1);
const bchoose=(n,k)=>{let t=1n;for(let i=1;i<=k;i++)t=t*BigInt(n-i+1)/BigInt(i);return t;};
const ok=x=>{assert(x);tests++};
for(let d=1;d<=12;d++)for(let n=0;n<=d;n++){
 const q=Q(n,d),u=S(I,q),plus=A(I,q),w=V(V(Q(4),q),[plus[1]**2n,plus[0]**2n]);ok(T(q,w));ok(T(w,V(Q(4),q)));
 for(let L=0;L<7;L++){
  const c=Array.from({length:L+1},()=>Z);
  let pp=Z;
  for(let k=0;k<=L;k++){
   pp=A(pp,V(q,V(Q(k+1,2**k),P(u,k))));
   for(let i=0;i<=k;i++)c[i]=A(c[i],Q((i%2?-1n:1n)*BigInt(k+1)*bchoose(k,i),2**k));
  }
  const p=c.reduce((z,cj,i)=>A(z,V(cj,P(q,i+1))),Z), dL=Q(L+3,2**(L+2)),B=(L+1)*(L+2)/2;
  const l1=c.reduce((z,cj)=>A(z,[cj[0]<0n?-cj[0]:cj[0],cj[1]]),Z);
  ok(T(p,pp)&&T(pp,p));ok(T(l1,Q(B)));ok(T(p,w));ok(T(V(S(I,dL),w),p));
  for(let ell=1;ell<5;ell++){
   const M=2*(L+1)+ell+8,m=i=>A(P(q,i),P(q,M-i)),D=S(m(1),m(1+ell)),J=V(S(I,P(q,ell)),S(I,P(q,M-ell-2)));
   ok(T(D,w));ok(T(V(Q(1,4),V(w,J)),D));
   const s=c.reduce((z,ci,i)=>A(z,V(ci,S(m(i+1),m(i+1+ell)))),Z);
   const wr=c.reduce((z,ci,i)=>A(z,V(ci,P(q,M-(i+1)-ell))),Z);
   const v=V(w,S(I,P(q,ell))),sw=V(S(I,P(q,ell)),S(p,wr)),r=Q(B*ell,M-L-ell);
   ok(T(s,sw)&&T(sw,s));ok(T(S(s,r),v));ok(T(V(S(I,dL),v),A(s,r)));
  }
 }
}
console.log(tests+" exact rational checks");
