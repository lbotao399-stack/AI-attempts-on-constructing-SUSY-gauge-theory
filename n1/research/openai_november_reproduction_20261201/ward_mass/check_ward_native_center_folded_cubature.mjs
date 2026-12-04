import assert from 'node:assert/strict';
const G=(a,b)=>b?G(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=G(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
const M=([a,b],[c,d])=>q(a*c,b*d),D=([a,b],[c,d])=>q(a*d,b*c),A=([a,b],[c,d])=>q(a*d+b*c,b*d),S=([a,b],[c,d])=>q(a*d-b*c,b*d);
const Q=q(1),Z=q(0),P=([a,b],e)=>e<0?q(b**BigInt(-e),a**BigInt(-e)):q(a**BigInt(e),b**BigInt(e));
const sum=x=>x.reduce(A,Z),rng=n=>Array.from({length:n},(_,i)=>i);
const F=n=>{let z=1n;for(let j=2;j<=n;j++)z*=BigInt(j);return z;};
let checks=0;const eq=(a,b)=>{assert.deepStrictEqual(a,b);checks++;},ok=b=>{assert(b);checks++;};
const dot=(p,m)=>sum(p.map((x,j)=>M(x,m[j]))),cosh=x=>D(A(x,P(x,-1)),q(2)),sinh=x=>D(S(x,P(x,-1)),q(2));
const char=(i,x,y)=>P(q(x),i&1).map((u,j)=>u*P(q(y),i>>1)[j]);
for(let h=1;h<=5;h++)for(let k=1;k<=5;k++)for(let t=1;t<=5;t++){
 const H=q(h,3),K=q(k,2),T=q(t,4),L=A(M(T,cosh(M(H,K))),M(P(T,-1),cosh(D(H,K))));
 const v=[Q,D(A(M(T,sinh(M(H,K))),M(P(T,-1),sinh(D(H,K)))),L),
 D(S(M(T,sinh(M(H,K))),M(P(T,-1),sinh(D(H,K)))),L),
 D(S(M(T,cosh(M(H,K))),M(P(T,-1),cosh(D(H,K)))),L)];
 const state=[1,-1].flatMap(x=>[1,-1].map(y=>({x,y,w:M(M(P(H,x),P(K,y)),P(T,x*y))})));
 const p0=sum(state.map(s=>s.w)),p=state.map(s=>D(s.w,p0));
 eq(p0,M(q(2),L));
 for(let i=0;i<4;i++)eq(dot(p,state.map(({x,y})=>char(i,x,y))),v[i]);
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)eq(dot(p,state.map(({x,y})=>M(S(char(a,x,y),v[a]),S(char(b,x,y),v[b])))),S(v[a^b],M(v[a],v[b])));
 const l=[q(2),q(-3,7),q(h,4),q(-1,5)],r=[q(1),q(k-2,3),q(t,7),q(4,9)];
 const phy=state.map(({x,y})=>M(dot(l,rng(4).map(j=>char(j,x,y))),dot(r,rng(4).map(j=>char(j,x,y)))));
 eq(dot(p,phy),sum(l.flatMap((a,i)=>r.map((b,j)=>M(M(a,b),v[i^j])))));
}
const sphere=n=>n%2?Z:q(F(n),4n**BigInt(n/2)*F(n/2)*F(n/2+1));
const bin=(n,j)=>F(n)/(F(j)*F(n-j));
const beta=(j,b)=>{
 let u=Q;
 for(let i=0;i<j;i++)u=M(u,q(2*i+1,2*(i+2)));
 for(let i=0;i<b;i++)u=M(u,q(2*i+3,2*(i+j+2)));
 return u;
};
for(let j=0;j<=12;j++)for(let b=0;b<=9;b++)eq(beta(j,b),sum(rng(b+1).map(k=>M(q((-1n)**BigInt(k)*bin(b,k)),sphere(2*(j+k))))));
for(let e=0;e<=14;e++)for(let b=0;2*b+e<=14;b++)for(let h=0;h<=5;h++){
 const full=sum(rng(15).map(n=>M(q(BigInt(h)**BigInt(n),F(n)),sum(rng(b+1).map(k=>M(q((-1n)**BigInt(k)*bin(b,k)),sphere(e+n+2*k)))))));
 const p=e%2;
 const fold=sum(rng(15).filter(n=>n%2===p).map(n=>M(q(BigInt(h)**BigInt(n),F(n)),beta((e+n)/2,b))));
 eq(full,fold);
 if(p&&h===0)eq(fold,Z);
 ok((e-p)/2+b <= (p?6:7));
}
eq(q(4*8*15),q(480));eq(q(4*7*14),q(392));eq(q(4*(8*15+7*14)),q(872));eq(q(4*7*13),q(364));
console.log(checks+' exact native center/folded-cubature checks');
