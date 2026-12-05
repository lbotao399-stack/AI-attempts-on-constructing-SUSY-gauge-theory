import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const R=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];};
const A=([a,b],[c,d])=>R(a*d+c*b,b*d),M=([a,b],[c,d])=>R(a*c,b*d);
const N=([a,b])=>[-a,b],D=(a,b)=>M(a,R(b[1],b[0])),S=(a,b)=>A(a,N(b));
const p=(a,n)=>n===0?R(1):M(a,p(a,n-1));
const Z=R(0),O=R(1),C0=[Z,Z],C1=[O,Z];
const ca=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])],cn=([a,b])=>[N(a),N(b)],cs=(a,b)=>ca(a,cn(b));
const cm=(a,b)=>[S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))];
const conjug=([a,b])=>[a,N(b)],scale=(a,x)=>[M(a[0],x),M(a[1],x)];
const absq=(x)=>cm(x,conjug(x))[0];
const prod=a=>a.reduce(M,O),sum=a=>a.reduce(A,Z);
const cnorm=v=>sum(v.map(absq));
const ip=(v,w)=>v.reduce((p,x,j)=>ca(p,cm(conjug(x),w[j])),C0);
const lift=(v,x)=>v.flatMap(c=>[c,cm(c,x)]);
const form=(zs,ms)=>{
 let cur=[C1],der=[C0];
 for(const z of zs){
   const w=cs(C1,z),zm=ca(z,scale(w,ms));
   der=lift(der,zm).map((x,i)=>i%2?ca(x,cm(cur[i>>1],w)):x);
   cur=lift(cur,zm);
 }
 return [cur,der];
};
const lte=(a,b)=>S(b,a)[0]>=0n;
let checks=0;
const eq=(a,b)=>{assert.equal(S(a,b)[0],0n);checks++};
const yes=x=>{assert.ok(x);checks++};
const circle=(u,v)=>{u=BigInt(u);v=BigInt(v);const d=u*u+v*v;return [R(u*u,d),R(u*v,d)];};
function pm(a,b){return Array.from({length:a.length+b.length-1},(_,i)=>sum(a.map((c,j)=>i-j>=0&&i-j<b.length?M(c,b[i-j]):Z)));}
for(let h=0;h<108;h++){
 const n=h%4,k=(h>>2)%4, reals=[...Array(n).fill(C0),...Array(k).fill(C1)],P=[circle(1+h%7,2+h%5)];
 if(h%3!==0)P.push(circle(2+h%4,3+h%11));
 if(h%9===0)P.length=0;
 const zs=[...reals,...P.flatMap(z=>[z,conjug(z)])],L=zs.length,m=R(h%13,13),m2=p(m,2);
 const [v0]=form(zs,Z),[vm,vp]=form(zs,m),r=zs.map(absq),s=r.map(x=>S(O,x)),rr=zs.map(z=>absq(ca(z,scale(cs(C1,z),m))));
 const q=prod(r.map((x,j)=>A(O,D(M(m2,s[j]),A(O,x)))));
 const b=prod(P.map(z=>{const a=scale(cm(conjug(z),cs(C1,z)),D(O,A(O,absq(z))));eq(a[0],Z);return A(O,M(m2,absq(a)));}));
 const nv=cnorm(v0),delta=cnorm(vm.map((x,i)=>cs(x,v0[i])));
 eq(D(cnorm(vm),nv),q);
 const tr=ip(v0,vm);eq(tr[1],Z);eq(D(tr[0],nv),b);eq(D(delta,nv),S(A(q,O),M(R(2),b)));
 yes(lte(D(delta,nv),S(p(A(O,m2),L),O)));
 const first=sum(s.map((s,j)=>D(s,p(A(O,rr[j]),2)))),sec=M(m2,p(sum(s.map((s,j)=>D(s,A(O,rr[j])))),2));
 eq(D(cnorm(vp),cnorm(vm)),A(first,sec));yes(lte(A(first,sec),A(R(L),M(m2,R(L*L)))));
 let cp=[...Array(n).fill(Z),O];
 for(const z of P){const a=absq(z);cp=pm(cp,[a,Z,S(O,a)]);}
 const p0=cp[0],p1=cp[1]??Z,pp=sum(cp.map((a,j)=>M(a,p(m,j))));
 eq(sum(cp),O);eq(p1,n===1?prod(P.map(absq)):Z);
 const vacuum=vm.at(-1);eq(vacuum[0],pp);eq(vacuum[1],Z);
 yes(lte(S(pp,p0),A(M(m,p1),M(m2,S(S(O,p0),p1)))));
}
console.log({fixtures:108,checks});
